const GROUP_LOOKUPS = 500;
// By default the graph does not draw every problem: the leaves under one parent (children with no
// children of their own) are drawn as one node per status code ("12 × THM"), which keeps their
// count and status visible. Clicking such a node lists them; "expand" draws them one by one
// (per parent), and "every problem" draws all leaves everywhere. Problems that need attention (an
// status that is not the expected one, a genuine error), the focus and the root are always drawn alone.
let gExpanded = new Set(), gEvery = false;
function shortName(n) {
  const sep = n.includes("/") ? "/" : ".", p = n.split(sep);
  return p.length > 2 ? "…" + sep + p.slice(-2).join(sep) : n;
}
// A box's label wraps between the segments of a name (a zero-width space after each `.`, `/`, `_`
// and `:`, where cytoscape may break a line), never inside one, as the tables' names do.
const graphLabel = (t) => t.replace(/([./_:])(?=.)/g, "$1\u200b");
// A group's title, cut at a word to fit its box in three lines (the problem page has the rest).
const boxTitle = (t) => t.length <= 44 ? t : t.slice(0, 43).replace(/\s+\S*$/, "") + "…";
// The problem graph is drawn in the workspace tokens on screen (app.css), resolved through a probe:
// a custom property holds its `light-dark()` pair unresolved, a colour that uses it is resolved for
// the theme on screen. So the canvas reads as the page does in both themes, with no filter, and a
// change of theme restyles the graph in place (restyleProblemGraph).
function problemGraphStyle() {
  const probe = document.body.appendChild(document.createElement("i"));
  probe.hidden = true;
  const tok = (name) => { probe.style.color = `var(${name})`; return getComputedStyle(probe).color; };
  const t = {
    surface: tok("--color-surface"), sunken: tok("--color-sunken"), ink: tok("--color-ink"), muted: tok("--color-ink-muted"),
    line: tok("--color-line-strong"), gray: tok("--color-label-gray"), link: tok("--color-link"), linkSoft: tok("--color-link-soft"),
    critical: tok("--color-critical"), criticalSoft: tok("--color-critical-soft"), red: tok("--color-label-red"), blue: tok("--color-label-blue"),
    focus: tok("--series-4"), font: getComputedStyle(document.body).fontFamily,
  };
  probe.remove();
  return [
    { selector: "node", style: { label: "data(label)", "text-wrap": "wrap", "text-overflow-wrap": "whitespace", "text-max-width": 156,
      "font-family": t.font, "font-size": 12, "line-height": 1.2, "text-valign": "center", "text-halign": "center",
      width: 172, height: 46, shape: "round-rectangle", "background-color": t.surface, color: t.ink, "text-outline-width": 0,
      "border-width": 1, "border-color": t.gray } },
    { selector: "node[att = 'bad']", style: { "background-color": t.criticalSoft, "border-color": t.critical, "border-width": 2, color: t.critical } },
    { selector: "node[att = 'dep']", style: { color: t.muted, "background-color": t.sunken } },
    { selector: "node[stack = 1]", style: { width: 120, height: 34, "background-color": t.sunken, "border-color": t.line, "border-width": 1,
      "underlay-color": t.line, "underlay-opacity": 1, "underlay-padding": 3, "underlay-shape": "round-rectangle" } },
    { selector: "node[group = 1]", style: { shape: "rectangle", "background-color": t.linkSoft, color: t.ink, width: 200, height: 64,
      "text-max-width": 188, "border-width": 2, "border-color": t.link, "font-weight": 600 } },
    { selector: "node[detached = 1]", style: { "border-style": "dashed", opacity: 0.75 } },
    { selector: "node[root = 1]", style: { "border-width": 3, "border-color": t.ink } },
    { selector: "node[focus = 1]", style: { "underlay-color": t.focus, "underlay-opacity": 0.45, "underlay-padding": 6 } },
    { selector: "node:selected", style: { "overlay-color": t.link, "overlay-opacity": 0.2 } },
    { selector: "edge", style: { width: 1.5, "curve-style": "bezier", "target-arrow-shape": "triangle", "arrow-scale": 0.8,
      "line-color": t.gray, "target-arrow-color": t.gray } },
    { selector: "edge[kind = 'refute']", style: { "line-style": "dashed", "line-color": t.red, "target-arrow-color": t.red } },
    { selector: "edge[kind = 'instance']", style: { "line-style": "dotted", "line-color": t.blue, "target-arrow-color": t.blue } },
    { selector: "edge[via != '']", style: { width: 2.4 } },
  ];
}
function restyleProblemGraph() { if (cy) cy.style(problemGraphStyle()); }
async function graph(focus) {
  const local = (await tq("projects", "SELECT root FROM projects WHERE origin = 'local' AND root <> '' ORDER BY name LIMIT 1"))[0];
  const root = (local && local.root) || "";
  focus = focus || root || ((await q("SELECT name FROM problems ORDER BY name LIMIT 1"))[0] || {}).name || "";
  const html = `<div class="controls">
    <label>focus <input type="text" id="gfocus" list="gnames" size="44" value="${esc(focus)}"></label>
    <datalist id="gnames"></datalist>
    <label>depth <input type="number" id="gdepth" min="1" max="999" value="99" style="width:4em"></label>
    <label>max nodes <input type="number" id="gmax" min="10" max="5000" value="300" style="width:5em"></label>
    <label><input type="checkbox" id="gdet"> detached problems</label>
    <label title="draw every leaf problem instead of one node per parent and status"><input type="checkbox" id="gevery"${gEvery ? " checked" : ""}> every problem</label>
    <button id="gdraw">Draw</button> <button id="gfit">Fit</button></div>
    <details class="graph-legend"${matchMedia("(min-width: 721px)").matches ? " open" : ""}><summary>Legend</summary><ul>
      <li>${statusBadge({ summary: "THM", verdict: "holds", arity: 0 })} status (<a href="#/statuses">what the codes mean</a>)</li>
      <li>${statusBadge({ summary: "UNS", verdict: "unknown", arity: 1, expect: "THM" })} contrary to the expected status</li>
      <li>${statusBadge({ summary: "CSA", verdict: "fails", arity: 1, expect: "UNS" })} less than expected</li>
      <li><span class="gk gk-group"></span> group (holds / fails / unknown children)</li>
      <li><span class="gk gk-stack"></span> leaves stacked by status (click: list, expand)</li>
      <li><span class="gk gk-root"></span> root</li>
      <li><span class="gk gk-focus"></span> focus</li>
      <li><span class="gk gk-detached"></span> detached</li>
      <li><span class="gk gk-bad"></span> needs attention</li>
      <li><span class="ge ge-proved"></span> proved</li>
      <li><span class="ge ge-refute"></span> refutation route</li>
      <li><span class="ge ge-instance"></span> instance</li>
    </ul></details>
    <p id="gcount" class="graph-count muted"></p>
    <div id="graphwrap"><div id="cy"></div><div id="side"><p class="muted">Click a node for its details; double-click to refocus.</p></div></div>`;
  const init = async () => {
    const draw = () => !$("#gfocus") ? Promise.resolve() : drawGraph($("#gfocus").value.trim(), +$("#gdepth").value || 99, +$("#gmax").value || 300, $("#gdet").checked, root)
      .catch((e) => {
        if (e instanceof Superseded) return;
        if (e instanceof SourceChanged) { $("#main").innerHTML = changedNotice(e); wireChangedNotice($("#main")); return; }
        $("#gcount").innerHTML = `<span class="err">${esc(e.message || e)}</span>`;
      }).then(updateStats);
    $("#gdraw").addEventListener("click", draw);
    window.addEventListener("explore:theme", restyleProblemGraph);
    $("#gevery").addEventListener("change", (e) => { gEvery = e.target.checked; gExpanded = new Set(); draw(); });
    window.explore.redrawGraph = draw;
    $("#gfocus").addEventListener("keydown", (e) => { if (e.key === "Enter") draw(); });
    $("#gfit").addEventListener("click", () => cy && cy.fit(undefined, 20));
    // Suggestions: the first 30 problem names containing the text (read from the name index).
    let timer = null;
    $("#gfocus").addEventListener("input", () => {
      clearTimeout(timer);
      timer = setTimeout(async () => {
        if (!$("#gfocus")) return;
        const t = $("#gfocus").value.trim();
        if (t.length < 2) return;
        const rows = await q("SELECT name FROM problems WHERE instr(name, ?) > 0 ORDER BY name LIMIT 30", [t]);
        $("#gnames").innerHTML = rows.map((r) => `<option value="${esc(r.name)}">`).join("");
        updateStats();
      }, 300);
    });
    await draw();
  };
  return { html, init, dispose: () => {
    window.removeEventListener("explore:theme", restyleProblemGraph);
    if (cy) { cy.destroy(); cy = null; }
  } };
}
// Nodes: the focus's parents (up to 50), then whole levels below the focus, down to `depth` levels
// and while the total stays within `maxNodes` (dagre is slow on thousands of nodes). Each level is
// one bounded query for the edges out of the previous level.
async function drawGraph(focus, depth, maxNodes, withDetached, root) {
  const exists = async (n) => n && (await q("SELECT 1 AS x FROM problems WHERE name = ?", [n])).length > 0;
  let note = "";
  if (!(await exists(focus))) { if (focus) note = ` · no problem ${focus}`; focus = root; }
  const keep = new Set(), out = new Map();
  // The edges out of `names`, at most `cap` rows in all. Rows come in parent order, so when the
  // cap cuts a read every parent before the cut is complete; `out` records only complete ones.
  // Returns whether every parent was read.
  const cap = 4 * maxNodes;
  const fetchOut = async (names) => {
    const todo = names.filter((n) => !out.has(n)).sort();
    let budget = cap;
    for (let i = 0; i < todo.length; i += 300) {
      const part = todo.slice(i, i + 300);
      const rows = await q(`SELECT parent, child, kind, via FROM edges WHERE parent IN (${ph(part.length)}) ORDER BY parent LIMIT ${budget + 1}`, part);
      const cut = rows.length > budget ? rows[budget].parent : null;
      for (const n of part) if (cut === null || n < cut) out.set(n, []);
      for (const e of rows) if (out.has(e.parent) && e.parent !== cut) out.get(e.parent).push(e);
      if (cut !== null) return false;
      budget -= rows.length;
    }
    return true;
  };
  if (await exists(focus)) {
    const parents = await q("SELECT DISTINCT parent FROM edges WHERE child = ? LIMIT 50", [focus]);
    for (const r of parents) keep.add(r.parent);
    keep.add(focus);
    let frontier = [focus];
    for (let d = 0; d < depth && frontier.length; d++) {
      const complete = await fetchOut(frontier);
      const next = new Set();
      for (const n of frontier) for (const e of out.get(n) || []) if (!keep.has(e.child)) next.add(e.child);
      if (!complete) { note += ` · stopped at depth ${d} (the next level has more than ${cap} edges; raise max nodes or refocus)`; break; }
      if (next.size && keep.size + next.size > maxNodes) { note += ` · stopped at depth ${d} (next level has ${next.size} nodes; raise max nodes or refocus)`; break; }
      for (const n of next) keep.add(n);
      frontier = [...next];
    }
    await fetchOut([...keep]);
  }
  if (withDetached && keep.size < maxNodes) {
    for (const r of await q("SELECT name FROM problems WHERE detached = 1 ORDER BY name LIMIT ?", [maxNodes - keep.size])) keep.add(r.name);
    await fetchOut([...keep]);
  }
  // Node data from indexes where possible: group-ness from objects(kind, name), detached-ness,
  // verdicts by problem; titles only for groups.
  // Sort the bind parameters so the build-time traversal can populate the same cache keys.
  const names = [...keep].sort();
  const groupSet = new Set((await inChunks("SELECT name FROM objects WHERE kind = 'group' AND name IN ($)", names)).map((r) => r.name));
  const detached = new Set((await inChunks("SELECT name FROM problems WHERE detached = 1 AND name IN ($)", names)).map((r) => r.name));
  const titles = new Map((await inChunks("SELECT name, title FROM problems WHERE name IN ($)", [...groupSet].sort())).map((r) => [r.name, r.title]));
  // Statuses (with expectations and markings) of the drawn problems, and of up to GROUP_LOOKUPS
  // children of groups that are not drawn, for the groups' tallies; the rest are unchecked.
  const checked = new Set();
  const lookUp = async (ns) => {
    for (const n of ns) checked.add(n);
    await resolve(ns.map((n) => ({ problem: n })), ["problem"], HINTS, false);
  };
  await lookUp(names);
  const hiddenChildren = [...new Set([...groupSet].flatMap((g) => (out.get(g) || []).map((e) => e.child)).filter((c) => !checked.has(c)))];
  await lookUp(hiddenChildren.slice(0, GROUP_LOOKUPS));
  const gv = new Map();
  for (const g of groupSet) {
    const c = { holds: 0, fails: 0, unknown: 0, unchecked: 0 };
    for (const e of out.get(g) || []) c[checked.has(e.child) ? verdictOf.get(e.child) || "unknown" : "unchecked"]++;
    gv.set(g, c);
  }
  // Leaves grouped under their parent by status code. A leaf is a problem read to have no
  // children; it stays alone when it is the focus or the root, needs attention, or its parent is
  // expanded. A leaf with several parents is counted under each.
  const isLeaf = (n) => out.has(n) && out.get(n).length === 0 && !groupSet.has(n);
  const alone = (n) => n === focus || n === root || (statusInfo(statusOf.get(n)) || {}).cls === "bad";
  const stacks = new Map();   // "parent\u0000code" -> { parent, code, kind, members }
  const stacked = new Set();
  if (!gEvery) for (const p of keep) {
    if (gExpanded.has(p)) continue;
    for (const e of out.get(p) || []) {
      const c = e.child;
      if (!keep.has(c) || !isLeaf(c) || alone(c)) continue;
      const code = (statusInfo(statusOf.get(c)) || {}).code || "none";
      const k = p + "\u0000" + code + "\u0000" + e.kind;
      if (!stacks.has(k)) stacks.set(k, { parent: p, code, kind: e.kind, members: [] });
      stacks.get(k).members.push(c);
    }
  }
  // a stack of one is just the problem
  for (const [k, st] of stacks) if (st.members.length < 2) stacks.delete(k);
  for (const st of stacks.values()) for (const m of st.members) stacked.add(m);
  // a stacked leaf is drawn alone too where another parent of it is expanded
  const underExpanded = new Set([...keep].filter((p) => gExpanded.has(p)).flatMap((p) => (out.get(p) || []).map((e) => e.child)));
  const drawnAlone = (n) => !stacked.has(n) || underExpanded.has(n);
  const els = [];
  const shown = [...keep].filter(drawnAlone);
  for (const n of shown) {
    const isGroup = groupSet.has(n);
    let label = graphLabel(shortName(n));
    if (isGroup) {
      const c = gv.get(n);
      label = graphLabel(titles.get(n) ? boxTitle(titles.get(n)) : shortName(n)) +
        (out.has(n) ? "\n" + c.holds + " / " + c.fails + " / " + c.unknown + (c.unchecked ? " · " + c.unchecked + " unchecked" : "") : "");
    } else {
      const i = statusInfo(statusOf.get(n));
      if (i) label += "\n" + i.code + (i.outcome === "contrary" || i.outcome === "error" ? " ≠ " + (i.expectCode || "expected") : i.outcome === "weaker" && i.expect ? " (expected " + i.expectCode + ")" : "");
    }
    const hidden = (out.get(n) || []).filter((e) => !keep.has(e.child)).length;
    if (hidden) label += ` (+${hidden} hidden)`;
    else if (!out.has(n)) label += " (+ more, not read)";
    const si = statusInfo(statusOf.get(n)) || {};
    const cls = si.cls === "bad" ? "bad" : si.dep ? "dep" : "";
    els.push({ data: { id: n, label, att: cls, group: isGroup ? 1 : 0, detached: detached.has(n) ? 1 : 0, root: n === root ? 1 : 0, focus: n === focus ? 1 : 0 } });
  }
  const drawn = new Set(shown);
  let i = 0, nStacks = 0;
  for (const st of stacks.values()) {
    const id = "stack:" + (nStacks++);
    st.id = id;
    const loose = st.members.filter((m) => !drawn.has(m));
    if (!loose.length) continue;
    els.push({ data: { id, label: `${loose.length} × ${statusCode(st.code)}`, stack: 1, att: "", group: 0, detached: 0, root: 0, focus: 0 } });
    els.push({ data: { id: "e" + (i++), source: st.parent, target: id, kind: st.kind, via: "" } });
  }
  for (const n of shown) for (const e of out.get(n) || []) if (drawn.has(e.child)) els.push({ data: { id: "e" + (i++), source: e.parent, target: e.child, kind: e.kind, via: e.via || "" } });
  const nStacked = [...stacked].filter((n) => !drawn.has(n)).length;
  $("#gcount").textContent = `${keep.size} problems (${shown.length} drawn` + (nStacked ? `, ${nStacked} in ${nStacks} stacks` : "") + `), ${i} edges${note}`;
  window.explore.graph = { problems: keep.size, drawn: shown.length, stacks: nStacks, stacked: nStacked,
    stackMembers: [...stacked].filter((n) => !drawn.has(n)) };
  if (cy) cy.destroy();
  cy = cytoscape({
    container: $("#cy"), elements: els, minZoom: 0.05,
    style: problemGraphStyle(),
    layout: { name: "dagre", rankDir: "TB", nodeSep: 20, rankSep: 50, animate: false },
  });
  const side = async (h) => { const html = await h; $("#side").innerHTML = html; updateStats(); };
  const stackOf = new Map([...stacks.values()].map((st) => [st.id, st]));
  cy.on("tap", "node", (e) => {
    const st = stackOf.get(e.target.id());
    if (!st) return side(problemDetail(e.target.id()));
    side(table(st.members.map((m) => ({ problem: m })), ["problem"]).then((t) =>
      `<h2>${st.members.length} × ${esc(statusCode(st.code))} <span class="muted" title="${esc(statusText(st.code))}">(${esc((StatusSemantics.DISPLAY_CODES[statusCode(st.code)] || {}).name || st.code)})</span> under ${link("problem", st.parent, shortName(st.parent))}</h2>` +
      `<p class="muted">leaves (no children of their own) by ${esc(st.kind)} edges</p>` +
      `<p><button type="button" id="gexpand">Expand: draw them one by one</button></p>` + t)).then(() => {
      const b = $("#gexpand");
      if (b) b.addEventListener("click", () => { gExpanded.add(st.parent); window.explore.redrawGraph(); });
    });
  });
  cy.on("dbltap", "node", (e) => { if (!stackOf.has(e.target.id())) location.hash = href("graph", e.target.id()); });
  cy.on("tap", "edge", (e) => { const d = e.target.data();
    side(dl({ parent: d.source, child: d.target, kind: d.kind, via: d.via || null }).then((x) => "<h2>Edge</h2>" + x)); });
  // A wide level makes "fit" unreadable: then zoom in on the focus instead, at a size its labels
  // read at, with its parents and children from the top of the canvas when they fit.
  const f = cy.getElementById(focus);
  if (cy.zoom() < 0.5 && f.length) {
    cy.zoom(0.9); cy.center(f);
    const top = f.closedNeighborhood().renderedBoundingBox();
    if (top.h < cy.height() - 80) cy.panBy({ x: 0, y: 40 - top.y1 });
  }
  if (focus && cy.getElementById(focus).length) await side(problemDetail(focus));
}

registerView({ id: "graph", title: "Graph", nav: 20, render: graph });
