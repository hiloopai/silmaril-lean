// The Summary page is the shell's (explore-app views/Summary.tsx, with the status codes page,
// views/Statuses.tsx); what it still asks of this runtime: the details disclosure and the help
// dialog.

// The holds/fails/unknown coarsening of a status (as `sil project check`): UNS fails only for a
// closed (arity 0) problem; `contingent` fails; otherwise the `szs` table's verdict.
const COARSE = "CASE WHEN st.status = 'UNS' AND p.arity = 0 THEN 'fails' WHEN st.status = 'contingent' THEN 'fails' " +
  "ELSE coalesce(z.verdict, 'unknown') END";

// A link to the namespace browser filtered by `params` (the shell's Browse view reads them).
function browseHref(path, params) {
  const qs = new URLSearchParams(params || {}).toString();
  return "#/browse/" + encodeURIComponent(path || "") + (qs ? "?" + qs : "");
}

// General Silmaril Projects help + optional project-specific help when configured.
async function openHelpDialog() {
  const proj = await tq("projects", "SELECT * FROM projects WHERE origin = 'local' LIMIT 1").catch(() => []);
  const local = proj[0] || null;
  const projName = (local && local.name) || (PROJECT_META && PROJECT_META.name) || "this project";
  const projDesc = (local && local.description) || (PROJECT_META && PROJECT_META.description) || "";
  const helpContextDoc = (PROJECT_META && PROJECT_META.helpDoc) || (PROJECT_META && PROJECT_META.docsIndex) || "projects/README.md";
  let projectSpecificHtml = "";
  if (PROJECT_META && PROJECT_META.helpDoc) {
    try {
      const r = await fetch("_docs/" + PROJECT_META.helpDoc.split("/").map(encodeURIComponent).join("/"));
      if (r.ok) {
        const md = await r.text();
        projectSpecificHtml = `<section class="help-project-section" data-project-help="doc"><h3>Project help (${esc(projName)})</h3>` +
          `<div class="doc-body">${ProjectDocs.renderMarkdown(md, PROJECT_META.helpDoc, {
            sourceRepo: SOURCE && SOURCE.repo,
            sourceRev: SOURCE && SOURCE.rev,
            repoFile: typeof repoFile === "function" ? repoFile : null,
          })}</div></section>`;
      }
    } catch { /* fall back gracefully */ }
  } else if (PROJECT_META && PROJECT_META.help) {
    projectSpecificHtml = `<section class="help-project-section" data-project-help="inline"><h3>Project help (${esc(projName)})</h3>` +
      `<div class="doc-body">${ProjectDocs.renderMarkdown(PROJECT_META.help, helpContextDoc, {
        sourceRepo: SOURCE && SOURCE.repo,
        sourceRev: SOURCE && SOURCE.rev,
        repoFile: typeof repoFile === "function" ? repoFile : null,
      })}</div></section>`;
  }

  const docsIndex = PROJECT_META && PROJECT_META.docsIndex;
  const docsLink = docsIndex
    ? `<li><a href="${esc(ProjectDocs.docsRouteHref(docsIndex, ""))}" class="help-nav-link">Project documentation</a>: read the rendered project guides and diagrams inline.</li>`
    : "";

  const body = (projDesc ? `<p class="help-proj-desc"><b>${esc(projName)}:</b> ${esc(projDesc)}</p>` : "") +
    projectSpecificHtml +
    `<section class="help-general-section" data-general-help="1"><h3>Exploring a Silmaril project</h3>` +
    `<p>A Silmaril project records content-addressed <b>artifacts</b>, typed <b>values</b> parsed under <b>formats</b>, formal <b>problems</b> and their <b>answers</b> (Lean theorems), organized in a problem DAG.</p>` +
    `<ul>` +
    docsLink +
    `<li><b>Summary &amp; Needs attention:</b> active open problems and any status that differs from its expected outcome. Search across all active open problems by name or title and step through pages.</li>` +
    `<li><b>Status badges:</b> closed problems (no parameters) read <span class="st">THM</span> (proved), <span class="st">CTH</span> (disproved) or <span class="st">OPN</span> (open). Parameterized predicates read <span class="st">TAU</span>, <span class="st">UNS</span>, <span class="st">SAT</span>, <span class="st">CSA</span> or <span class="st">NOC</span>. See <a href="#/statuses" class="help-nav-link">What the codes mean</a>.</li>` +
    `<li><b>Browse &amp; Graph:</b> walk dotted problem namespaces in <a href="#/browse" class="help-nav-link">Browse</a>, or inspect the proof DAG and stacked leaves in <a href="#/graph" class="help-nav-link">Graph</a>.</li>` +
    `<li><b>Database &amp; SQL:</b> the header button shows whether the SQLite database is read lazily via HTTP Range requests or loaded whole, and lets you open another database file or run queries in <a href="#/sql" class="help-nav-link">SQL</a>.</li>` +
    `</ul></section>`;
  const d = dialog({ title: "Silmaril Projects Help", body });
  d.el.classList.add("dlg-wide");
  let closeTargetHash = null;
  d.el.addEventListener("close", () => {
    if (closeTargetHash && location.hash !== closeTargetHash) {
      location.hash = closeTargetHash;
    }
  });
  if (typeof ProjectDocs.hydrateMermaidDiagrams === "function") {
    ProjectDocs.hydrateMermaidDiagrams(d.el).catch(() => {});
  }
  const helpRoutePrefix = `#/docs/${helpContextDoc.split("/").map(encodeURIComponent).join("/")}#`;
  for (const a of d.el.querySelectorAll("a[href^='#']")) {
    a.addEventListener("click", (ev) => {
      const hrefAttr = a.getAttribute("href") || "";
      if (hrefAttr.startsWith(helpRoutePrefix)) {
        const rawFrag = hrefAttr.slice(helpRoutePrefix.length);
        let frag = rawFrag;
        try { frag = decodeURIComponent(rawFrag); } catch { /* keep raw */ }
        for (const el of d.el.querySelectorAll("[data-doc-anchor], [id]")) {
          if (el.getAttribute("data-doc-anchor") === frag || el.id === frag) {
            ev.preventDefault();
            el.scrollIntoView({ block: "start" });
            return;
          }
        }
      }
      if (hrefAttr.startsWith("#/")) {
        ev.preventDefault();
        closeTargetHash = hrefAttr;
        d.close();
      }
    });
  }
}

// The Summary page's "Counts, verdicts, groups and metadata" disclosure (the shell's Summary view
// calls it when the disclosure opens): every query here is an aggregate or has a LIMIT.
async function summaryDetails(local, proj, problemsOnly) {
  let h = "";
  h += local ? await dl(local) : '<p class="muted">no local project row</p>';
  const counts = [
    ...await tq("objects", "SELECT kind, count(*) AS n FROM objects GROUP BY kind"),
    ...await tq("artifacts", "SELECT 'artifact' AS kind, count(*) AS n FROM artifacts"),
    ...await tq("edges", "SELECT 'edge:' || kind AS kind, count(*) AS n FROM edges GROUP BY kind"),
    ...await tq("answers", "SELECT 'answer' AS kind, count(*) AS n FROM answers")];
  h += '<div class="grid"><div><h2>Objects by kind</h2>' + await table(counts) + "</div>";
  const codes = new Map();
  for (const e of problemsOnly) codes.set(e.st.code, (codes.get(e.st.code) || 0) + 1);
  h += "<div><h2>Problems by status</h2>" + await table(StatusSemantics.DISPLAY_ORDER.filter((c) => codes.get(c)).map((c) =>
    ({ status: c, meaning: StatusSemantics.DISPLAY_CODES[c].text, problems: codes.get(c) })), ["status", "meaning", "problems"],
    { render: { status: (r) => `<a href="${browseHref("", { status: r.status })}"><span class="st">${esc(r.status)}</span></a>` } }) + "</div>";
  if (tables.has("statuses")) {
    h += "<div><h2>Stored statuses by SZS code</h2>" + await table(await q(
      `SELECT st.status AS code, z.name, ${COARSE} AS verdict, count(*) AS statuses, count(DISTINCT st.problem) AS problems ` +
      "FROM statuses st LEFT JOIN szs z ON z.code = st.status LEFT JOIN problems p ON p.name = st.problem GROUP BY 1, 3 ORDER BY 3, 1 LIMIT 200")) +
      '<p class="muted">As stored, before the reading by arity. holds = THM; fails = CSA, contingent, UNS of a closed problem; unknown = the rest.</p></div>';
  }
  h += "</div>";
  if (tables.has("objects") && tables.has("edges")) {
    const ng = (await q("SELECT count(*) AS n FROM objects WHERE kind = 'group'"))[0].n;
    if (ng) {
      const gs = await q("SELECT name AS group_name FROM objects WHERE kind = 'group' ORDER BY name LIMIT 100");
      h += `<h2>Groups (${ng})</h2>` + await table(gs, null, { hints: { group_name: "problem" } }) +
        (ng > 100 ? '<p class="muted">the first 100 groups</p>' : "");
    }
  }
  h += "<h2>Meta</h2>" + await table(await tq("meta", "SELECT * FROM meta LIMIT 100"));
  if (proj.length > 1) h += "<h2>Projects</h2>" + await table(proj, ["name", "origin", "version", "root", "url", "rev"]);
  return h;
}
