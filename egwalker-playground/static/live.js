'use strict';
const $ = id => document.getElementById(id);
const doc = $('document');
const colors = ['#5752bf','#209e8c','#8c69d6','#cb7a32','#3578b4','#bb547f'];
const token = () => Array.from(crypto.getRandomValues(new Uint8Array(16)), x=>x.toString(16).padStart(2,'0')).join('');

// Per-tab, per-workspace identity. Locks prevent duplicated tabs from sharing it.
async function egReplicaToken(workspace, fresh) {
  const key = 'egwalker.replica.v1.' + workspace;
  let candidate;
  try { candidate = sessionStorage.getItem(key); } catch (_) {}
  if (!/^[a-f0-9]{32}$/.test(candidate || '')) candidate = fresh();
  const save = value => { try { sessionStorage.setItem(key, value); } catch (_) {} return value; };
  if (!navigator.locks || !navigator.locks.request) {
    // Without exclusive locks, reuse only on reload; other navigations get fresh IDs.
    const nav = performance.getEntriesByType('navigation')[0];
    return save(nav && nav.type === 'reload' ? candidate : fresh());
  }
  for (;;) {
    const acquired = await new Promise(resolve => {
      navigator.locks.request('egwalker.replica.' + workspace + '.' + candidate,
        {ifAvailable: true}, lock => {
          resolve(!!lock);
          if (lock) return new Promise(() => {}); // released when the page is destroyed
        }).catch(() => resolve(null));
    });
    if (acquired === null) return save(fresh());
    if (acquired) return save(candidate);
    candidate = fresh();
  }
}

const client = egReplicaToken("text", token);
let epoch = null, pollBusy = false, transition = 0, blocked = false, connected = false, version = null, baseText = '', lastText = '', pending = null, unsent = [], busy = false, manualOffline = false, composing = false, before = null, timer = null, retry = null, ready = false, maxText = 500, failures = 0;
// Bounded exponential backoff with jitter: failed merges cannot flood the server.
const backoff = () => Math.min(30000, 1500 * 2 ** Math.min(failures++, 5)) * (0.75 + Math.random() * 0.5);
const cp = s => Array.from(s);
const cpIndex = (s,n) => cp(s.slice(0,n)).length;
function showTab(){
  const tab=location.hash==='#playground'?'sandbox':location.hash==='#history'?'history':location.hash==='#canvas'||location.hash==='#canvas-replay'?'canvas':'live';
  for(const name of ['live','history','canvas','sandbox']){
    $(name+'Panel').hidden=name!==tab;
    const button=$(name+'Tab');button.classList.toggle('selected',name===tab);
    if(name===tab)button.setAttribute('aria-current','page');else button.removeAttribute('aria-current');
  }
  if(tab==='sandbox'&&!$('sandboxFrame').getAttribute('src'))$('sandboxFrame').src='/sandbox';
  window.dispatchEvent(new CustomEvent('eg-tab',{detail:tab}));
}
$('liveTab').onclick=()=>{location.hash='live';}; $('historyTab').onclick=()=>{location.hash='history';}; $('sandboxTab').onclick=()=>{location.hash='playground';}; $('canvasTab').onclick=()=>{location.hash='canvas';};
window.addEventListener('hashchange',showTab); showTab();
function status(kind,message){connected=kind==='online';$('connection').dataset.state=kind; $('statusText').textContent=message;}
function note(message=''){$('notice').textContent=message; $('notice').hidden=!message;}
function saveLabel(){ $('saveStatus').textContent=blocked?'Draft not submitted · copy before reloading':manualOffline?'Offline · changes stay in this tab':pending||unsent.length?'Saving changes…':ready&&connected?'All changes synchronized':'Connecting…'; $('charCount').textContent=`${cp(doc.value).length} characters`; }
function renderPresence(s){
  const count=s.participants.length; $('participantCount').textContent=`${count} collaborator${count===1?'':'s'}`;
  $('avatars').replaceChildren(...s.participants.slice(0,8).map(p=>{const el=document.createElement('span');el.className='avatar';el.style.background=colors[(p.id-1)%colors.length];el.textContent=p.guest??p.id;el.title=p.name+` (replica ${p.id})`+(p.id===s.replica?' (you)':'');return el;}));
}
async function api(endpoint, body={}){
  const response=await fetch('/live-api/'+endpoint,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({client:await client,...body}),cache:'no-store',signal:AbortSignal.timeout(35000)});
  const s=await response.json(); if(!response.ok){const e=Error(s.error||'Request failed');e.httpStatus=response.status;throw e;} return s;
}
function replaceText(s){
  // Preserve the caret approximately across remote changes (not a verified cursor algorithm).
  const old=doc.value; if(old===s){lastText=s;return;} let start=doc.selectionStart,end=doc.selectionEnd;
  let prefix=0; while(prefix<old.length && prefix<s.length && old[prefix]===s[prefix])prefix++;
  let suffix=0;while(suffix<old.length-prefix&&suffix<s.length-prefix&&old[old.length-1-suffix]===s[s.length-1-suffix])suffix++;
  const map=p=>p<=prefix?p:p>=old.length-suffix?p+s.length-old.length:prefix;
  doc.value=s; lastText=s;
  if(document.activeElement===doc) doc.setSelectionRange(Math.max(0,map(start)),Math.max(0,map(end)));
}
function applyState(s){epoch=s.epoch;version=s.version;baseText=s.text;replaceText(s.text);maxText=s.max_text;ready=true;doc.disabled=false;$('offline').disabled=false;renderPresence(s);status('online','Connected');note();saveLabel();}
async function poll(){
  if(manualOffline||busy||pollBusy||blocked||pending||unsent.length||composing)return;
  const priorVersion=version, priorTransition=transition;
  pollBusy=true;
  try{const s=await api('state');if(manualOffline||busy||pending||unsent.length||composing||version!==priorVersion||transition!==priorTransition)return;if(s.epoch===epoch&&s.version<version)return;applyState(s);}
  catch(e){if(!manualOffline&&transition===priorTransition){status('waiting','Reconnecting');note(e.message);saveLabel();}}
  finally{pollBusy=false;}
}
// Derive an explicit splice relative to the document the user actually saw.
// Prefer the pre-edit selection so deleting one of several identical characters
// targets the right insertion identity. Unknown edit types use a minimal diff.
function splice(oldText,newText,selection){
  const a=cp(oldText), b=cp(newText), n=a.length, m=b.length;
  if(oldText===newText)return null;
  if(selection&&selection.old===oldText){
    let i=selection.start,j=selection.end;
    if(i===j&&m<n){if(selection.type.includes('Backward'))i=j-(n-m);else j=i+(n-m);}
    const inserted=m-(n-(j-i));
    if(i>=0&&j>=i&&j<=n&&inserted>=0){const value=b.slice(i,i+inserted).join('');if(a.slice(0,i).join('')+value+a.slice(j).join('')===newText)return {start:i,delete:j-i,insert:value};}
  }
  let i=0,j=0;while(i<n&&i<m&&a[i]===b[i])i++;while(j<n-i&&j<m-i&&a[n-1-j]===b[m-1-j])j++;
  return {start:i,delete:n-i-j,insert:b.slice(i,m-j).join('')};
}
function capture(e){if(composing)return;before={old:doc.value,start:cpIndex(doc.value,doc.selectionStart),end:cpIndex(doc.value,doc.selectionEnd),type:e.inputType||''};}
function registerInput(){if(composing)return;const target=doc.value;if(cp(target).length>maxText){doc.value=lastText;note(`Demo limit: ${maxText} characters.`);return;}const op=splice(lastText,target,before);before=null;if(op){unsent.push(op);lastText=target;saveLabel();schedule();}}
doc.addEventListener('beforeinput',capture);doc.addEventListener('input',registerInput);doc.addEventListener('compositionstart',()=>{composing=true;});doc.addEventListener('compositionend',()=>{composing=false;registerInput();});
function schedule(delay=100){clearTimeout(timer);if(!manualOffline)timer=setTimeout(flush,delay);}
async function flush(){
  if(!ready||manualOffline||busy||blocked||composing)return;
  if(!pending&&unsent.length){pending={epoch,base:version,operations:unsent,request:token()};unsent=[];}
  if(!pending)return;
  busy=true;transition++;$('offline').disabled=true;saveLabel();
  try{
    const s=await api('edit',pending);pending=null;failures=0;renderPresence(s);
    if(manualOffline||unsent.length||composing){version=s.branch_version;baseText=s.branch_text;}
    else{version=s.version;baseText=s.text;replaceText(s.text);}
    if(!manualOffline){status('online','Connected');note();}
  }catch(e){status(manualOffline?'offline':'waiting',manualOffline?'Offline':'Retrying');note(e.message+' Your draft is still here.');clearTimeout(retry);if(e.httpStatus===400){blocked=true;note(e.message+' Copy your draft before reloading.');}else if(!manualOffline)retry=setTimeout(flush,backoff());}
  finally{busy=false;$('offline').disabled=false;saveLabel();if(!blocked&&!pending&&unsent.length)schedule(failures?backoff():100);}
}
$('offline').onclick=async()=>{
  if(busy)return;transition++;manualOffline=!manualOffline; $('offlineLabel').textContent=manualOffline?'Reconnect':'Go offline';
  if(manualOffline){clearTimeout(timer);clearTimeout(retry);status('offline','Offline');note('You are editing independently. Reconnect to merge your changes.');try{await api('offline');}catch(_){} }
  else{status('waiting','Reconnecting');if(!blocked){note();if(pending||unsent.length)flush();else poll();}}
  saveLabel();
};
$('share').onclick=async()=>{const url=new URL(location.href);url.pathname='/';url.search='';url.hash='live';try{await navigator.clipboard.writeText(url.href);$('share').querySelector('span').textContent='Copied!';setTimeout(()=>$('share').querySelector('span').textContent='Share link',1600);}catch(_){window.prompt('Copy this link',url.href);}};
window.addEventListener('online',()=>{if(!manualOffline){if(pending||unsent.length)flush();else poll();}});
window.addEventListener('beforeunload',e=>{if(pending||unsent.length||composing){e.preventDefault();e.returnValue='';}});
setInterval(poll,1000);poll();
