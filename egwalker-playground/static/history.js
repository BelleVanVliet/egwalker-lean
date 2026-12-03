'use strict';
(() => {
const el=id=>document.getElementById(id);
const ns='http://www.w3.org/2000/svg';
const palette=['#5752bf','#209e8c','#8c69d6','#cb7a32','#3578b4','#bb547f'];
const color=id=>id===0?'#8793a6':palette[(id-1)%palette.length];
const idOf=e=>`${e.replica}:${e.seq}`;
const name=id=>id===0?'Initial text':`Guest ${id}`;
let snapshot=null, current=0, playing=false, generation=0, loading=false, playTimer=null, nodes=[], requests=Promise.resolve();
function note(text=''){el('historyNotice').textContent=text;}
async function call(path,body={}){const r=await fetch('/live-api/'+path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body),cache:'no-store',signal:AbortSignal.timeout(55000)});const data=await r.json();if(!r.ok)throw Error(data.error||'Replay failed');return data;}
function svg(tag,attrs={},text){const n=document.createElementNS(ns,tag);for(const [k,v] of Object.entries(attrs))n.setAttribute(k,v);if(text!==undefined)n.textContent=text;return n;}
function draw(){
 const host=el('historyGraph');host.replaceChildren();nodes=[];
 const events=snapshot.events, ids=[...new Set(events.map(e=>e.id.replica))].sort((a,b)=>a-b);
 el('historyLegend').replaceChildren(...ids.map(id=>{const span=document.createElement('span'),dot=document.createElement('i');dot.style.background=color(id);span.append(dot,document.createTextNode(name(id)));return span;}));
 if(!events.length){host.textContent='No edits yet.';return;}
 const row=new Map(ids.map((id,i)=>[id,i])),pos=new Map();
 const width=Math.max(720,events.length*88+30),height=Math.max(130,ids.length*80+30);
 const root=svg('svg',{width,height,viewBox:`0 0 ${width} ${height}`,'aria-label':'Causal graph in replay order'});
 const defs=svg('defs'),marker=svg('marker',{id:'historyArrow',viewBox:'0 0 8 8',refX:7,refY:4,markerWidth:6,markerHeight:6,orient:'auto-start-reverse'});marker.append(svg('path',{d:'M0 0 L8 4 L0 8 Z',fill:'#a3afc5'}));defs.append(marker);root.append(defs);
 events.forEach((e,i)=>pos.set(idOf(e.id),{x:18+i*88,y:15+row.get(e.id.replica)*80}));
 for(const e of events){const p=pos.get(idOf(e.id));for(const parent of e.parents){const q=pos.get(idOf(parent));if(q)root.append(svg('path',{d:`M${q.x+67} ${q.y+23} C${q.x+76} ${q.y+23},${p.x-10} ${p.y+23},${p.x} ${p.y+23}`,stroke:'#a3afc5','stroke-width':1.5,fill:'none','marker-end':'url(#historyArrow)'}));}}
 events.forEach((e,i)=>{const p=pos.get(idOf(e.id)),op=e.type==='insert'?`+${JSON.stringify(e.value)}`:'delete';const g=svg('g',{class:'event-node',transform:`translate(${p.x} ${p.y})`,tabindex:0,role:'button','aria-label':`Step ${i+1}: ${idOf(e.id)} ${op} at ${e.position}`});g.append(svg('rect',{width:67,height:46,rx:8,fill:color(e.id.replica),stroke:'#fff','stroke-width':1}),svg('text',{x:33.5,y:17,'text-anchor':'middle',fill:'white','font-size':11,'font-weight':700},idOf(e.id)),svg('text',{x:33.5,y:33,'text-anchor':'middle',fill:'white','font-size':10},`${op} @${e.position}`));g.addEventListener('click',()=>{stop();select(i+1);});g.addEventListener('keydown',ev=>{if(ev.key==='Enter'||ev.key===' '){ev.preventDefault();stop();select(i+1);}});nodes.push(g);root.append(g);});host.append(root);
}
function controls(){const total=snapshot?.events.length||0;el('historySlider').max=total;el('historySlider').value=current;el('historyStep').textContent=`${current} / ${total}`;el('historyPrev').disabled=current===0;el('historyNext').disabled=current>=total;el('historyPlay').disabled=!total;el('historyPlay').textContent=playing?'Pause':'Play';nodes.forEach((n,i)=>{n.classList.toggle('current',i===current-1);n.classList.toggle('future',i>=current);});}
function stop(){playing=false;clearTimeout(playTimer);controls();}
function display(d){el('historyPrepare').textContent=d.prepare_before||'∅';el('historyAfter').textContent=d.prepare_after||'∅';el('historyEffect').textContent=d.effect||'∅';const e=d.event;el('historyEvent').textContent=e?`${idOf(e.id)} · ${e.type==='insert'?'Insert '+JSON.stringify(e.value):'Delete'} at ${e.position}`:'Empty history';el('historyParents').textContent=e?.parents.map(idOf).join(', ')||'None';el('historyRetreat').textContent=d.retreat.join(', ')||'None';el('historyAdvance').textContent=d.advance.join(', ')||'None';}
async function select(step){if(!snapshot)return;current=Math.max(0,Math.min(step,snapshot.events.length));const stamp=++generation;controls();const g=nodes[current-1];if(g){const host=el('historyGraph'),x=18+(current-1)*88;host.scrollLeft=Math.max(0,x-host.clientWidth/2);const y=g.getBoundingClientRect().top-host.getBoundingClientRect().top+host.scrollTop;if(y<host.scrollTop||y+46>host.scrollTop+host.clientHeight)host.scrollTop=Math.max(0,y-40);}loading=true;note('Replaying selected causal history…');for(const id of ['historyPrepare','historyAfter','historyEffect','historyEvent','historyParents','historyRetreat','historyAdvance'])el(id).textContent='…';try{const params={epoch:snapshot.epoch,version:snapshot.version,step:current};const job=requests.then(()=>stamp===generation?call('history-step',params):null);requests=job.catch(()=>{});const d=await job;if(stamp!==generation)return;display(d);note();}catch(e){if(stamp!==generation)return;note(e.message);stop();}finally{if(stamp===generation){loading=false;if(playing){if(current>=snapshot.events.length)stop();else playTimer=setTimeout(()=>select(current+1),600);}}}}
async function refresh(){stop();const stamp=++generation;note('Loading live document history…');try{const s=await call('history');if(stamp!==generation)return;snapshot=s;el('historyCount').textContent=`${s.events.length} events · Version ${s.version}`;draw();await select(s.events.length);}catch(e){if(stamp===generation)note(e.message);}}
el('historyRefresh').onclick=refresh;el('historyPrev').onclick=()=>{stop();select(current-1);};el('historyNext').onclick=()=>{stop();select(current+1);};el('historySlider').oninput=e=>{stop();current=Number(e.target.value);generation++;controls();note('Release slider to replay this step.');};el('historySlider').onchange=e=>select(Number(e.target.value));el('historyPlay').onclick=()=>{if(playing)return stop();if(!snapshot)return;playing=true;select(current>=snapshot.events.length?0:current+1);};window.addEventListener('eg-tab',e=>{if(e.detail==='history')refresh();else{stop();generation++;}});if(!el('historyPanel').hidden)refresh();
})();
