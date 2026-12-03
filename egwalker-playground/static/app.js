
let state = null;
let selectedStep = -1;
let playing = false;
let playTimer = null;

// Keep track of edits that have not yet been sent.
const pending = new Map();
const drafts = new Map();

// Serialize requests so that edits cannot arrive out of order.
let queue = Promise.resolve();

const $ = id => document.getElementById(id);

const escapeHtml = value =>
  String(value).replace(/[&<>"']/g, char => ({
    "&": "&amp;",
    "<": "&lt;",
    ">": "&gt;",
    '"': "&quot;",
    "'": "&#39;"
  }[char]));

async function api(path, data = {}) {
  const response = await fetch("/api/" + path, {
    method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify(data)
  });

  let result;

  try {
    result = await response.json();
  } catch {
    throw new Error(
      `Server error ${response.status}: ${response.statusText || "no details"}`
    );
  }

  if (!response.ok) {
    throw new Error(result.error || "Request failed");
  }

  return result;
}

function enqueue(task) {
  const operation = queue.then(task);

  // Allow later operations even after an error.
  queue = operation.catch(() => {});

  return operation;
}

async function refresh() {
  const response = await fetch("/api/state");

  if (!response.ok) {
    throw new Error("Unable to load document state");
  }

  state = await response.json();
  render();
}

function submit(path, data = {}) {
  return submitLatest(path, () => data);
}

function submitLatest(path, makeData) {
  return enqueue(async () => {
    const data = makeData();

    if (data === null) {
      return;
    }

    try {
      state = await api(path, data);
      selectedStep = state.trace.length - 1;
      render();
    } catch (error) {
      alert(error.message);
      await refresh();
    }
  });
}

// ----------------------------------------------------
// Editing and synchronization
// ----------------------------------------------------

function scheduleEdit(replica, text) {
  drafts.set(replica, text);

  clearTimeout(pending.get(replica));

  const timer = setTimeout(() => {
    pending.delete(replica);
    commitEdit(replica);
  }, 50);

  pending.set(replica, timer);
}

function commitEdit(replica) {
  clearTimeout(pending.get(replica));
  pending.delete(replica);

  if (!drafts.has(replica)) {
    return Promise.resolve();
  }

  // Read the draft when the request actually starts, not now: keystrokes
  // typed while an earlier Lean merge is running are sent together as one
  // edit, so slow merges never build up a backlog of requests.
  return submitLatest("edit", () => {
    if (!drafts.has(replica)) {
      return null;
    }

    const text = drafts.get(replica);
    drafts.delete(replica);

    return {replica, text};
  });
}

async function flushEdits() {
  const replicas = [...drafts.keys()];

  for (const replica of replicas) {
    clearTimeout(pending.get(replica));
    pending.delete(replica);
    await commitEdit(replica);
  }

  await queue;
}

async function addReplica() {
  await flushEdits();
  await submit("add-replica");
}


async function removeReplica(replica) {
  await flushEdits();

  const confirmed = confirm(
    `Remove ${replicaName(replica)}?\n\n` +
    "Edits already synchronized with other replicas " +
    "will be preserved. Private offline edits may be lost."
  );

  if (!confirmed) return;

  await submit("remove-replica", {replica});
}


async function toggleOnline(replica, online) {
  await flushEdits();
  await submit("set-online", {replica, online});
}

async function mergeAll() {
  await flushEdits();
  await submit("merge");
}

async function resetAll() {
  pauseReplay();
  await flushEdits();

  const initialText = $("initialText")?.value ?? "";

  drafts.clear();
  pending.forEach(timer => clearTimeout(timer));
  pending.clear();

  await submit("reset", {initial_text: initialText});
}

// ----------------------------------------------------
// Dynamic replica panels
// ----------------------------------------------------

const COLORS = [
  "#4c72dc",
  "#d89b35",
  "#22a06b",
  "#a855f7",
  "#e05c80",
  "#0891b2",
  "#ea580c",
  "#64748b"
];

function replicaColor(replica) {
  if (replica === "INIT") return "#778397";

  const index = replica.charCodeAt(0) - 65;
  return COLORS[((index % COLORS.length) +
    COLORS.length) % COLORS.length];
}

function replicaName(id) {
  const names = {
    A: "Alice",
    B: "Bob",
    C: "Charlie",
    D: "Dana",
    E: "Eve",
    F: "Frank",
    G: "Grace",
    H: "Henry"
  };

  return names[id] || `Replica ${id}`;
}

function renderReplicas() {
  const container = $("editors");
  if (!container || !state) return;

  const replicas = Object.values(state.replicas);

  // Only rebuild panels when replicas are added or removed.
  const currentIds = [...container.querySelectorAll(
    "[data-replica]"
  )].map(element => element.dataset.replica);

  const newIds = replicas.map(replica => replica.id);

  if (currentIds.join(",") !== newIds.join(",")) {
    container.innerHTML = replicas.map(replica => `
      <section class="editor-card"
        data-replica="${escapeHtml(replica.id)}">

        <div class="editor-header">
          <div class="editor-identity">
            <span class="replica-dot"
              style="background:${replicaColor(replica.id)}">
            </span>

            <strong>${escapeHtml(
              replicaName(replica.id)
            )}</strong>

            <span class="replica-id">
              Replica ${escapeHtml(replica.id)}
            </span>
          </div>


          <div class="replica-actions">
            <label class="connection-control">
              <input type="checkbox"
                class="online-toggle"
                data-id="${escapeHtml(replica.id)}">

              <span class="connection-label"></span>
            </label>

            <button
              type="button"
              class="remove-replica"
              data-id="${escapeHtml(replica.id)}"
              title="Remove replica"
              aria-label="Remove ${escapeHtml(replicaName(replica.id))}">
              &times;
            </button>
          </div>

        </div>

        <textarea
          class="replica-input"
          data-id="${escapeHtml(replica.id)}"
          spellcheck="false"
          aria-label="${escapeHtml(
            replicaName(replica.id)
          )} document"></textarea>

        <div class="editor-footer">
          <span class="character-count"></span>
          <span class="event-count"></span>
        </div>
      </section>
    `).join("");
  }

  for (const replica of replicas) {
    const card = [...container.querySelectorAll(
      "[data-replica]"
    )].find(element =>
      element.dataset.replica === replica.id
    );

    if (!card) continue;

    const input = card.querySelector(".replica-input");
    const toggle = card.querySelector(".online-toggle");
    const label = card.querySelector(".connection-label");

    const draft = drafts.get(replica.id);

    // Do not overwrite what the user is currently typing.
    if (draft === undefined &&
        document.activeElement !== input) {
      input.value = replica.text;
    }

    toggle.checked = replica.online;

    label.textContent = replica.online
      ? "Online"
      : "Offline";

    card.classList.toggle("offline", !replica.online);

    card.querySelector(".character-count").textContent =
      `${replica.text.length} characters`;

    card.querySelector(".event-count").textContent =
      `${replica.event_count} events`;
  }

  const addButton = $("addReplica");

  if (addButton) {
    addButton.disabled =
      replicas.length >= state.max_replicas;
  }
}

// ----------------------------------------------------
// Event graph
// ----------------------------------------------------

function renderGraph() {
  const graph = $("graph");
  if (!graph || !state) return;

  if (!state.events.length) {
    graph.innerHTML =
      '<span class="empty">No events yet.</span>';
    return;
  }

  const events = state.events;
  const byId = Object.fromEntries(
    events.map(event => [event.id, event])
  );

  const depths = {};

  function depth(id) {
    if (depths[id] !== undefined) return depths[id];

    const event = byId[id];

    if (!event) return 0;

    depths[id] = event.parents.length
      ? Math.max(...event.parents.map(depth)) + 1
      : 0;

    return depths[id];
  }

  const levels = {};

  for (const event of events) {
    const d = depth(event.id);
    (levels[d] ??= []).push(event);
  }

  const positions = {};
  const gapX = 124;
  const gapY = 66;

  for (const [d, group] of Object.entries(levels)) {
    group.forEach((event, index) => {
      positions[event.id] = {
        x: 20 + index * gapX,
        y: 24 + Number(d) * gapY
      };
    });
  }

  const width = Math.max(
    390,
    ...Object.values(positions).map(p => p.x + 120)
  );

  const height = Math.max(
    130,
    ...Object.values(positions).map(p => p.y + 55)
  );

  let html = `
    <svg xmlns="http://www.w3.org/2000/svg"
      viewBox="0 0 ${width} ${height}"
      style="width:${width}px;height:${height}px"
      aria-label="Event graph">
  `;

  for (const event of events) {
    const position = positions[event.id];

    for (const parent of event.parents) {
      const previous = positions[parent];
      if (!previous) continue;

      html += `
        <path d="M ${previous.x + 51} ${previous.y + 42}
                 L ${position.x + 51} ${position.y}"
          stroke="#b3c1d6"
          stroke-width="1.5"
          fill="none"/>
      `;
    }
  }

  for (const event of events) {
    const p = positions[event.id];
    const replica = event.id.split(":")[0];

    const color = replicaColor(replica);

    const operation = event.kind === "insert"
      ? `+${JSON.stringify(event.char)}`
      : "delete";

    html += `
      <rect x="${p.x}" y="${p.y}"
        width="102" height="42" rx="8"
        fill="${color}"/>

      <text x="${p.x + 51}" y="${p.y + 16}"
        fill="white" font-size="11"
        font-weight="700" text-anchor="middle">
        ${escapeHtml(event.id)}
      </text>

      <text x="${p.x + 51}" y="${p.y + 30}"
        fill="white" font-size="10"
        text-anchor="middle">
        ${escapeHtml(operation)} @${event.pos}
      </text>
    `;
  }

  graph.innerHTML = html + "</svg>";
}

// ----------------------------------------------------
// Document-state replay
// ----------------------------------------------------

function replayLength() {
  return state?.trace?.length ?? 0;
}

function renderReplay() {
  if (!state) return;

  const total = replayLength();

  // Step -1 represents the empty document before replay.
  const step = Math.max(
    -1,
    Math.min(selectedStep, total - 1)
  );

  selectedStep = step;

  const current = step >= 0
    ? state.trace[step]
    : null;

  const documentText = current
    ? current.effect
    : "";

  const documentElement = $("replayDocument");

  if (documentElement) {
    documentElement.textContent = documentText;
  }

  const slider = $("replaySlider");

  if (slider) {
    slider.min = 0;
    slider.max = total;
    slider.value = step + 1;
    slider.disabled = total === 0;
  }

  const label = $("replayLabel");

  if (label) {
    label.textContent =
      `Event ${step + 1} of ${total}`;
  }

  const playButton = $("replayPlay");

  if (playButton) {
    playButton.textContent =
      playing ? "Pause" : "Play replay";
    playButton.disabled = total === 0;
  }

  if ($("prev")) $("prev").disabled = step < 0;
  if ($("next")) $("next").disabled =
    step >= total - 1;
}

function setReplayStep(step) {
  selectedStep = Math.max(
    -1,
    Math.min(step, replayLength() - 1)
  );

  renderReplay();
  renderInspector();
}

function pauseReplay() {
  playing = false;

  if (playTimer !== null) {
    clearInterval(playTimer);
    playTimer = null;
  }

  renderReplay();
}

function startReplay() {
  if (!state?.trace?.length) return;

  pauseReplay();

  // Restart from the beginning when the replay is finished.
  if (selectedStep >= replayLength() - 1) {
    selectedStep = -1;
  }

  playing = true;
  renderReplay();

  playTimer = setInterval(() => {
    if (selectedStep >= replayLength() - 1) {
      pauseReplay();
      return;
    }

    setReplayStep(selectedStep + 1);
  }, 600);
}

function toggleReplay() {
  if (playing) {
    pauseReplay();
  } else {
    startReplay();
  }
}

// ----------------------------------------------------
// Eg-walker event inspector
// ----------------------------------------------------

function renderInspector() {
  const inspector = $("inspector");
  if (!inspector || !state) return;

  const trace = state.trace;

  if (selectedStep < 0 || !trace.length) {
    inspector.innerHTML =
      '<span class="empty">Select an event to inspect.</span>';
  } else {
    const t = trace[selectedStep];

    const operation = t.event.kind === "insert"
      ? `insert(${t.event.pos}, ${JSON.stringify(
          t.event.char
        )})`
      : `delete(${t.event.pos})`;

    inspector.innerHTML = `
      <div class="kv">
        <strong>Event</strong>
        <span>${escapeHtml(t.event.id)}</span>
      </div>

      <div class="kv">
        <strong>Operation</strong>
        <span>${escapeHtml(operation)}</span>
      </div>

      <div class="kv">
        <strong>Parents</strong>
        <span>${escapeHtml(
          t.event.parents.join(", ") || "none"
        )}</span>
      </div>

      <div class="kv">
        <strong>Retreat</strong>
        <span>${escapeHtml(
          t.retreat.join(", ") || "none"
        )}</span>
      </div>

      <div class="kv">
        <strong>Advance</strong>
        <span>${escapeHtml(
          t.advance.join(", ") || "none"
        )}</span>
      </div>

      <div class="kv">
        <strong>Target record</strong>
        <span>${escapeHtml(t.target)}</span>
      </div>

      <div class="kv">
        <strong>Effect text</strong>
        <span>${escapeHtml(
          JSON.stringify(t.effect)
        )}</span>
      </div>
    `;
  }

  const stepNumber = $("stepNumber");

  if (stepNumber) {
    stepNumber.textContent =
      `Step ${selectedStep + 1} of ${trace.length}`;
  }
}

// ----------------------------------------------------
// Character records and activity
// ----------------------------------------------------

function renderRecords() {
  const records = $("records");
  if (!records || !state) return;

  records.innerHTML = state.records.length
    ? state.records.map(record => `
        <div class="record ${
          record.visible ? "" : "deleted"
        }">
          <b>${escapeHtml(
            JSON.stringify(record.char)
          )}</b>
          <small>${escapeHtml(record.id)}</small>
        </div>
      `).join("")
    : '<span class="empty">No records yet.</span>';
}

function renderActivity() {
  const activity = $("activity");
  if (!activity || !state) return;

  activity.innerHTML = state.actions.length
    ? state.actions.slice().reverse()
        .map(action =>
          `<div>${escapeHtml(action)}</div>`
        ).join("")
    : '<span class="empty">No activity yet.</span>';
}

// ----------------------------------------------------
// Main rendering
// ----------------------------------------------------

function render() {
  if (!state) return;

  renderReplicas();

  if ($("preview")) {
    $("preview").textContent =
      JSON.stringify(state.merged_preview);
  }

  if ($("engineinfo") && state.engine) {
    $("engineinfo").textContent =
      `Merged by verified Lean · ${state.engine.merge_ms} ms` +
      (state.engine.merge_cached ? " (cached)" : "");

    $("engineinfo").title =
      `${state.engine.name}: ${state.engine.verified}`;
  }

  if ($("mergeinfo")) {
    $("mergeinfo").textContent = state.synced
      ? "All replicas share the same history"
      : "Replicas have different histories";
  }

  if ($("status")) {
    $("status").textContent = state.synced
      ? "● Histories synchronized"
      : "● Independent histories";

    $("status").className =
      "status" + (state.synced ? " synced" : "");
  }

  if ($("eventTotal")) {
    $("eventTotal").textContent =
      `${state.events.length} events`;
  }

  if ($("traceTotal")) {
    $("traceTotal").textContent = state.trace_omitted
      ? `trace hidden above ${state.trace_limit} events`
      : `${state.trace.length} steps`;
  }

  renderGraph();
  renderReplay();
  renderInspector();
  renderRecords();
  renderActivity();
}

// ----------------------------------------------------
// Event listeners
// ----------------------------------------------------

// Event delegation means this works for newly added replicas.
document.addEventListener("input", event => {
  if (event.target.matches(".replica-input")) {
    const replica = event.target.dataset.id;
    scheduleEdit(replica, event.target.value);
  }
});

document.addEventListener("change", async event => {
  if (event.target.matches(".online-toggle")) {
    const replica = event.target.dataset.id;
    const online = event.target.checked;

    await toggleOnline(replica, online);
  }
});


document.addEventListener("click", event => {
  const button = event.target.closest(".remove-replica");
  if (!button) return;

  removeReplica(button.dataset.id);
});


$("addReplica")?.addEventListener("click", addReplica);

$("merge")?.addEventListener("click", mergeAll);

$("reset")?.addEventListener("click", resetAll);

$("replayPlay")?.addEventListener(
  "click",
  toggleReplay
);

$("replaySlider")?.addEventListener("input", event => {
  pauseReplay();
  setReplayStep(Number(event.target.value) - 1);
});

$("prev")?.addEventListener("click", () => {
  pauseReplay();
  setReplayStep(selectedStep - 1);
});

$("next")?.addEventListener("click", () => {
  pauseReplay();
  setReplayStep(selectedStep + 1);
});

// Load initial state.
refresh().catch(error => alert(error.message));
