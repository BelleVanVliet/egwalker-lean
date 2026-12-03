/* Published dataset replay frames come from the executable Lean 4 algorithm.
 * (The live replica editor uses the same Lean code, through server.py.)
 * Authors' TypeScript is used for final-document reference comparison only.
 */
(() => {
  const $ = id => document.getElementById(id);
  const safe = value => String(value).replace(/[&<>"']/g, ch => ({'&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;', "'":'&#39;'}[ch]));
  const colors = ['#4c72dc', '#d89b35', '#22a06b', '#a855f7', '#e05c80', '#0891b2'];
  const ns = 'http://www.w3.org/2000/svg';
  let data = null;
  let current = 0; // 0 = before first event; N = after event N
  let timer = null;
  let dots = [];
  let edges = [];
  let lanes = new Map();
  let loadVersion = 0;
  // Only datasets whose license permits redistribution are published (see
  // DATASET_ATTRIBUTION.md). A1/A2 have no upstream license statement.
  const DATASETS = ['C2', 'S1'];
  const CC_BY = '<a href="https://creativecommons.org/licenses/by/4.0/" rel="license noopener" target="_blank">CC BY 4.0</a>';
  const CREDITS = {
    C2: `Dataset C2 (<em>clownschool</em>) by Joseph Gentle, from <a href="https://github.com/josephg/editing-traces" rel="noopener" target="_blank">josephg/editing-traces</a>, licensed ${CC_BY}.`,
    S1: `Dataset S1 (<em>automerge-paper</em>) by Martin Kleppmann and Alastair R. Beresford, from <a href="https://github.com/automerge/automerge-perf" rel="noopener" target="_blank">automerge/automerge-perf</a>, licensed ${CC_BY}.`,
  };
  const CREDIT_SUFFIX = ' Copy taken from <a href="https://github.com/josephg/egwalker-paper" rel="noopener" target="_blank">josephg/egwalker-paper</a> <code>datasets/</code>; changed: truncated to a prefix, normalized, and replayed into per-event frames.';

  function stop() {
    if (timer !== null) clearInterval(timer);
    timer = null;
    $('c2Play').textContent = current === (data?.totalEvents ?? 0) ? 'Replay' : 'Play';
  }
  function el(tag, attributes = {}) {
    const result = document.createElementNS(ns, tag);
    for (const [k,v] of Object.entries(attributes)) result.setAttribute(k, v);
    return result;
  }
  function graph() {
    const svg = $('c2Graph');
    svg.replaceChildren();
    dots = [];
    edges = [];
    const reps = [...new Set(data.frames.map(f => f.replica))].sort((a,b) => a-b);
    lanes = new Map(reps.map((rep, idx) => [rep, idx]));
    const pitch = 30, startX = 80, startY = 48, pitchY = 82;
    const width = startX * 2 + Math.max(0, data.totalEvents - 1) * pitch;
    const height = startY * 2 + Math.max(1, reps.length-1) * pitchY;
    svg.setAttribute('viewBox', `0 0 ${width} ${height}`);
    svg.style.width = `${width}px`;
    svg.style.height = `${height}px`;
    const positions = new Map();
    for (const [i, frame] of data.frames.entries()) {
      positions.set(frame.id, {x:startX+i*pitch, y:startY+lanes.get(frame.replica)*pitchY});
    }
    for (const [rep, lane] of lanes.entries()) {
      const y = startY + lane*pitchY;
      svg.append(el('line', {x1:30, y1:y, x2:width-45, y2:y, stroke:'#e1e7f0', 'stroke-dasharray':'4 7'}));
      const t = el('text',{x:13,y:y+4,'font-size':11,fill:'#657c9b'});
      t.textContent = `R${rep}`;
      svg.append(t);
    }
    for (const [i, frame] of data.frames.entries()) {
      const to = positions.get(frame.id);
      for (const parent of frame.parents) {
        const from = positions.get(parent);
        if (!from) continue;
        const line = el('path', {d:`M ${from.x} ${from.y} L ${to.x} ${to.y}`,stroke:'#bdc9da','stroke-width':1.2,fill:'none'});
        svg.append(line);
        edges.push({line, at:i+1});
      }
    }
    data.frames.forEach((frame, i) => {
      const {x,y} = positions.get(frame.id);
      const lane = lanes.get(frame.replica);
      const g = el('g',{role:'button', tabindex:'0', 'aria-label':`Event ${i+1}, ${frame.id}: ${frame.type}`});
      g.style.cursor = 'pointer';
      const dot = el('circle',{cx:x,cy:y,r:7,fill:colors[lane%colors.length],stroke:'#fff','stroke-width':2});
      const title = el('title');
      title.textContent = `${i+1}. ${frame.id}: ${frame.type}(${frame.position}${frame.value === null ? '' : ', '+JSON.stringify(frame.value)})`;
      dot.append(title);
      g.append(dot);
      g.addEventListener('click',()=>seek(i+1));
      g.addEventListener('keydown',ev => {if(ev.key==='Enter' || ev.key===' '){ev.preventDefault();seek(i+1);}});
      svg.append(g);
      dots.push(dot);
    });
    $('c2Legend').innerHTML = reps.map(r => `<span><i style="background:${colors[lanes.get(r)%colors.length]}"></i> Replica ${r}</span>`).join('');
  }
  function update() {
    if (!data) return;
    const total = data.totalEvents;
    const frame = current ? data.frames[current-1] : null;
    $('c2Step').textContent = `${current} / ${total}`;
    $('c2Slider').value = current;
    $('c2Back').disabled = current === 0;
    $('c2Next').disabled = current === total;
    $('c2Length').textContent = `${frame?.length ?? 0} characters`;
    $('c2Prepare').textContent = frame ? frame.prepare : '—';
    $('c2Effect').textContent = frame?.effect ?? '';
    if (!frame) {
      $('c2Inspector').innerHTML = '<span class="empty">Before event 1. Press Play or select an event.</span>';
    } else {
      const op = frame.type === 'insert' ? `insert(${frame.position}, ${JSON.stringify(frame.value)})` : `delete(${frame.position})`;
      const parents = frame.parents.join(', ') || 'none';
      $('c2Inspector').innerHTML = `<div><strong>Event</strong><span>${safe(frame.id)} · ${safe(op)}</span></div>
        <div><strong>Causal parents</strong><span>${safe(parents)}</span></div>
        <div><strong>Ancestors</strong><span>${frame.ancestorCount} causal predecessor events</span></div>
        <div><strong>Prepare index target</strong><span>${frame.type === 'delete' ? safe(JSON.stringify(frame.targetCharacter)) : '— (insertion)'}</span></div>
        <div><strong>Replay position</strong><span>${frame.number} of ${total}</span></div>`;
    }
    dots.forEach((dot,i) => {
      dot.style.opacity = i < current ? '1' : '.22';
      dot.setAttribute('r', i === current-1 ? 11 : 7);
      dot.setAttribute('stroke', i === current-1 ? '#17263f' : '#fff');
      dot.setAttribute('stroke-width', i === current-1 ? 3 : 2);
    });
    edges.forEach(({line,at}) => {line.style.opacity = at <= current ? '.85' : '.12';});
    if (current > 0) {
      const wrap = $('c2GraphWrap');
      const centerX = 80 + (current-1)*30;
      const desired = centerX - wrap.clientWidth/2;
      if (Math.abs(wrap.scrollLeft-desired) > wrap.clientWidth*.34) {
        wrap.scrollTo({left:Math.max(0,desired),behavior: timer === null ? 'smooth' : 'auto'});
      }
    }
    if (timer === null) $('c2Play').textContent = current === total ? 'Replay' : 'Play';
  }
  function seek(next) {
    if (!data) return;
    stop();
    current = Math.max(0,Math.min(data.totalEvents,next));
    update();
  }
  function play() {
    if (!data) return;
    if (timer !== null) {stop();return;}
    if (current === data.totalEvents) current=0;
    const ms = Number($('c2Speed').value);
    $('c2Play').textContent = 'Pause';
    timer = setInterval(() => {
      if (current >= data.totalEvents) {stop();return;}
      current++;
      update();
      if (current >= data.totalEvents) stop();
    },ms);
    update();
  }
  async function load() {
    const version = ++loadVersion;
    stop();
    data = null;
    current = 0;
    dots = [];
    edges = [];
    lanes = new Map();
    $('c2Graph').replaceChildren();
    $('c2Legend').replaceChildren();
    $('c2Prepare').textContent = '';
    $('c2Effect').textContent = '';
    $('c2Inspector').textContent = 'Loading Lean 4 frames...';
    $('c2Step').textContent = '0 / 0';
    $('c2Slider').max = 0;
    $('c2Slider').value = 0;
    $('c2Length').textContent = '— characters';
    $('c2Count').textContent = '— events';
    $('c2Transactions').textContent = '— transactions';
    $('c2Status').textContent = 'Loading Lean data...';
    $('c2Help').textContent = '';
    $('c2Help').classList.remove('ready');
    ['c2Back','c2Next','c2Play','c2Slider'].forEach(id => $(id).disabled = true);
    const dataset = $('c2Dataset').value;
    $('c2Credit').innerHTML = CREDITS[dataset] ? CREDITS[dataset] + CREDIT_SUFFIX : '';
    try {
      if (!DATASETS.includes(dataset)) throw Error('Unknown dataset');
      // Relative URL: resolves under the page's own path, so it works both at
      // the service root and behind a path prefix such as /eg-walker/.
      const res = await fetch(`${dataset.toLowerCase()}_replay.json`);
      if (!res.ok) throw Error(`${dataset} Lean replay has not been generated yet (HTTP ${res.status})`);
      const incoming = await res.json();
      if (version !== loadVersion) return;
      if (incoming.format !== 'egwalker-lean-replay-frames-v1' || !Array.isArray(incoming.frames) || incoming.frames.length !== incoming.totalEvents || incoming.dataset !== dataset) {
        throw Error(`Unexpected ${dataset} replay format: expected Lean-generated frames, not TypeScript frames`);
      }
      data = incoming;
      $('c2Status').textContent = `${data.totalEvents} Lean events`;
      $('c2Transactions').textContent = `${data.completedTransactions} complete transactions${data.partialTransaction ? ' + partial transaction' : ''}`;
      $('c2Count').textContent = `${data.totalEvents} events`;
      $('c2Slider').max = data.totalEvents;
      $('c2Help').textContent = `${dataset} · Actual Lean 4 prepare/effect snapshots · ${data.truncated ? 'prefix of published history' : 'complete published history'}${data.partialTransaction ? ' · ends within a transaction' : ''}. Generated with independent TypeScript final-document comparison.`;
      $('c2Help').classList.add('ready');
      ['c2Play','c2Slider'].forEach(id => $(id).disabled = false);
      graph();
      update();
    } catch (error) {
      if (version !== loadVersion) return;
      $('c2Status').textContent = 'Replay unavailable';
      $('c2Help').textContent = `${dataset} Lean animation could not be loaded. ${error.message}`;
      $('c2Inspector').textContent = 'No Lean data loaded.';
      console.info(error.message);
    }
  }
  $('c2Back').addEventListener('click',()=>seek(current-1));
  $('c2Next').addEventListener('click',()=>seek(current+1));
  $('c2Slider').addEventListener('input',ev=>seek(Number(ev.target.value)));
  $('c2Play').addEventListener('click',play);
  $('c2Speed').addEventListener('change',()=>{if(timer!==null){stop();play();}});
  $('c2Dataset').addEventListener('change', load);
  load();
})();
