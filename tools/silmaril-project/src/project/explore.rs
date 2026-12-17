//! `sil project explore`: a static site over the project database.
//!
//! The page (`explore.html`, next to this file) holds no data: it opens a separate SQLite file in
//! the browser. Over http(s) it tries `?db=<url>`, then the `db_urls` written here (relative to the
//! page). It reads the file lazily with sql.js-httpvfs (HTTP Range requests for page-aligned
//! blocks) when the server supports Range, and downloads it whole into sql.js otherwise. Over
//! `file://`, where browsers block `fetch`, the file is chosen with a file picker or dropped onto
//! the page.
//!
//! Everything the page loads is written next to it, so it makes no request elsewhere:
//! - `explore-assets/`: the app shell (`explore-app/dist`: Preact and its styles; system fonts), the view
//!   runtime `legacy.js` bundled from [`SCRIPTS`] (files in `explore/`), and the pinned libraries of
//!   `explore/vendor/` (sql.js, sql.js-httpvfs, cytoscape, dagre);
//! - `explore-data/`: data precomputed for the default database (`explore_data.rs`) and the source
//!   links' module map;
//! - `explore-sw.js` (the range cache) and `explore-mermaid.js`.
//!
//! The runtime's script is bundled from [`SCRIPTS`], in order: the shared runtime (loading,
//! routing, components) first, then one file per group of views, each registering its views with
//! `registerView`, then `main.js`, the bridge to the shell. A new view is a new file in
//! `explore/views/` and one line in [`SCRIPTS`] (before `main.js`). The Lean source layer
//! (`explore/lean/`: tokens, the text-search locator, HTML lines) comes before `provenance.js`,
//! which uses it; its files are DOM-free and load in Node's tests too.

use std::path::{Component, Path};

const TEMPLATE: &str = include_str!("explore.html");

/// One file of the page's script, by its path in `explore/`.
macro_rules! script {
    ($path:literal) => {
        ($path, include_str!(concat!("explore/", $path)))
    };
}

/// The page's script, in order: name (for messages and tests) and text.
pub const SCRIPTS: &[(&str, &str)] = &[
    script!("core.js"),
    script!("status.js"),
    script!("schema.js"),
    script!("axioms.js"),
    script!("ui.js"),
    script!("lean/tokenize.js"),
    script!("lean/locate.js"),
    script!("lean/render.js"),
    script!("provenance.js"),
    script!("table.js"),
    script!("vfs-transport.js"),
    script!("vfs.js"),
    script!("db.js"),
    script!("data.js"),
    script!("view-registry.js"),
    script!("navigation.js"),
    script!("router.js"),
    script!("graphs.js"),
    script!("vendor/marked.js"),
    script!("docs.js"),
    script!("views/docs.js"),
    script!("views/summary.js"),
    script!("views/progress.js"),
    script!("views/corpus.js"),
    script!("views/compiler.js"),
    script!("views/ir.js"),
    script!("views/graph.js"),
    script!("views/lists.js"),
    script!("views/details.js"),
    script!("views/artifact.js"),
    script!("views/machine.js"),
    script!("views/wasm.js"),
    script!("views/component-tests.js"),
    script!("views/wast.js"),
    script!("views/acceptors.js"),
    script!("sqlelf_status.js"),
    script!("elf_regions.js"),
    script!("views/elf.js"),
    script!("views/compiler-artifact.js"),
    script!("views/languages.js"),
    script!("views/systems.js"),
    script!("views/containers.js"),
    script!("views/logic.js"),
    script!("views/formal.js"),
    script!("views/named-logic.js"),
    script!("views/sql.js"),
    script!("views/source.js"),
    script!("shards.js"),
    script!("main.js"),
];

/// The view runtime (`explore-assets/legacy.js`): every file of [`SCRIPTS`], each after a comment
/// naming it.
pub fn script() -> String {
    let mut out = format!(
        "\"use strict\";\nconst LEAN_STANDARD_AXIOMS = {};\n",
        script_json(&serde_json::json!(crate::project::schema::STANDARD_AXIOMS))
    );
    for (name, text) in SCRIPTS {
        out.push_str(&format!("// ===== explore/{name} =====\n"));
        out.push_str(text);
        if !text.ends_with('\n') {
            out.push('\n');
        }
    }
    out
}

/// The service worker written next to the page (`explore-sw.js`): it keeps the database pages
/// read lazily across reloads, keyed by the version tag in their URLs.
pub const SERVICE_WORKER: &str = include_str!("explore-sw.js");

/// The service worker's file name, next to the page.
pub const SERVICE_WORKER_NAME: &str = "explore-sw.js";

/// The local pinned Mermaid 11.17.2 runtime written next to the page (`explore-mermaid.js`),
/// loaded on demand by the inline documentation view with no external CDN request.
pub const MERMAID_BUNDLE: &[u8] = include_bytes!("explore/vendor/mermaid.min.js");

/// The local Mermaid bundle's file name, next to the page.
pub const MERMAID_BUNDLE_NAME: &str = "explore-mermaid.js";

/// The directory of the page's assets, next to it.
pub const ASSETS_DIR: &str = "explore-assets";
/// The marker file of a directory `sil project explore` owns (it replaces it on every run).
const OWNED_MARKER: &str = ".silmaril-explore-generated";

/// The app shell (`explore-app`, built by `npm run build` into `explore-app/dist`), by its path in
/// `explore-assets/`.
pub const APP_ASSETS: &[(&str, &[u8])] = &[
    ("app.js", include_bytes!("../../explore-app/dist/app.js")),
    ("app.css", include_bytes!("../../explore-app/dist/app.css")),
];

/// The pinned libraries (`explore/vendor/README.md` lists their versions and SRI hashes), by
/// their path in `explore-assets/`.
pub const VENDOR_ASSETS: &[(&str, &[u8])] = &[
    (
        "vendor/sql.js-httpvfs/index.js",
        include_bytes!("explore/vendor/sql.js-httpvfs/index.js"),
    ),
    (
        "vendor/sql.js-httpvfs/sqlite.worker.js",
        include_bytes!("explore/vendor/sql.js-httpvfs/sqlite.worker.js"),
    ),
    (
        "vendor/sql.js-httpvfs/sql-wasm.wasm",
        include_bytes!("explore/vendor/sql.js-httpvfs/sql-wasm.wasm"),
    ),
    (
        "vendor/sql.js/sql-wasm.js",
        include_bytes!("explore/vendor/sql.js/sql-wasm.js"),
    ),
    (
        "vendor/sql.js/sql-wasm.wasm",
        include_bytes!("explore/vendor/sql.js/sql-wasm.wasm"),
    ),
    (
        "vendor/cytoscape/cytoscape.min.js",
        include_bytes!("explore/vendor/cytoscape/cytoscape.min.js"),
    ),
    (
        "vendor/dagre/dagre.min.js",
        include_bytes!("explore/vendor/dagre/dagre.min.js"),
    ),
    (
        "vendor/cytoscape-dagre/cytoscape-dagre.js",
        include_bytes!("explore/vendor/cytoscape-dagre/cytoscape-dagre.js"),
    ),
];

fn html_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// JSON that is safe inside a `<script type="application/json">` element.
fn script_json(v: &serde_json::Value) -> String {
    serde_json::to_string(v)
        .expect("JSON value serializes")
        .replace('<', "\\u003c")
        .replace('>', "\\u003e")
        .replace('&', "\\u0026")
        .replace('\u{2028}', "\\u2028")
        .replace('\u{2029}', "\\u2029")
}

/// What the page knows about its default database when it is generated: the size and SHA-256
/// of the file's bytes. The page compares them with what the server serves (a page and a
/// database from different deploys are reported, not mixed) and verifies whole downloads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DbMeta {
    pub build_id: Option<String>,
    pub size: u64,
    pub sha256: String,
}

/// Hash only the published file, in bounded memory even for a large corpus.
pub fn database_meta(path: &Path) -> std::io::Result<Option<DbMeta>> {
    use sha2::{Digest, Sha256};
    let mut file = match std::fs::File::open(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        result => result?,
    };
    let mut hash = Sha256::new();
    use std::io::Read;
    let mut buffer = [0u8; 65536];
    let mut size = 0;
    loop {
        let n = file.read(&mut buffer)?;
        if n == 0 {
            break;
        }
        hash.update(&buffer[..n]);
        size += n as u64;
    }
    Ok(Some(DbMeta {
        build_id: None,
        size,
        sha256: super::hash::hex(&hash.finalize()),
    }))
}

/// Where the project's Lean sources are published, for links from problems and answers to the
/// declarations' modules: a GitHub repository, a commit (links are pinned to it), and the file of
/// each module of the database that exists under the project's source directories.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceMeta {
    pub repo: String,
    pub rev: String,
    pub modules: std::collections::BTreeMap<String, String>,
}

/// Optional project metadata read from `silmaril.toml` at `explore` generation time: the
/// description (shown on the front page when the database row lacks one), optional
/// project-specific help (inline text or a relative `.md` path packaged under `_docs/`),
/// and the packaged documentation directory inventory.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProjectMeta {
    pub name: Option<String>,
    pub description: Option<String>,
    pub help: Option<String>,
    pub help_doc: Option<String>,
    pub docs_index: Option<String>,
    pub docs_dirs: Vec<String>,
    pub home: Option<HomeLink>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct HomeLink {
    pub href: String,
    pub label: String,
}

pub fn home_href(href: &str) -> Result<String, String> {
    let path = href.split(['?', '#']).next().unwrap_or_default();
    let valid = !href
        .chars()
        .any(|c| c.is_control() || c.is_whitespace() || c == '\\')
        && if let Some(rest) = path.strip_prefix("https://") {
            let authority = rest.split('/').next().unwrap_or_default();
            !authority.contains('@') && authority.parse::<ureq::http::uri::Authority>().is_ok()
        } else {
            !path.is_empty()
                && !path.starts_with("//")
                && !path.split('/').next().unwrap_or_default().contains(':')
        };
    valid
        .then(|| href.to_owned())
        .ok_or_else(|| "expected a relative path or an HTTPS URL with a host".into())
}

/// Whether `repo` is a GitHub repository URL the page may link to and read raw files from.
pub fn source_repo_ok(repo: &str) -> bool {
    let Some(rest) = repo.strip_prefix("https://github.com/") else {
        return false;
    };
    let seg = |s: &str| {
        !s.is_empty()
            && s != "."
            && s != ".."
            && s.chars()
                .all(|c| c.is_ascii_alphanumeric() || "-_.".contains(c))
    };
    matches!(rest.split('/').collect::<Vec<_>>()[..], [o, r] if seg(o) && seg(r))
}

/// Whether `rev` is a commit id (7 to 40 hex digits): links are pinned to one commit.
pub fn source_rev_ok(rev: &str) -> bool {
    (7..=40).contains(&rev.len()) && rev.chars().all(|c| c.is_ascii_hexdigit())
}

/// The page titled `title`, which tries `db_urls` (relative to the page) in order; `meta`
/// describes the first of them, when it was readable at generation time; `source`, when given,
/// lets the page link declarations to their Lean sources (the repository and commit are in the
/// page; the module map is `explore-data/source-meta.json`, see [`write_site`]); `project`, when
/// given, supplies optional manifest description, help and packaged documentation entry points.
#[cfg(test)]
pub fn page(
    title: &str,
    db_urls: &[String],
    vfs_chunk: Option<u32>,
    meta: Option<&DbMeta>,
    source: Option<&SourceMeta>,
    project: Option<&ProjectMeta>,
) -> String {
    page_with_data(title, db_urls, vfs_chunk, meta, source, project, &[])
}

/// [`page`], preloading the files of `explore-data/` the page reads first (`data`: their paths
/// in that directory, as [`crate::project::explore_data::Precomputed`] lists them).
pub fn page_with_data(
    title: &str,
    db_urls: &[String],
    vfs_chunk: Option<u32>,
    meta: Option<&DbMeta>,
    source: Option<&SourceMeta>,
    project: Option<&ProjectMeta>,
    data: &[&str],
) -> String {
    let build = meta.and_then(|m| m.build_id.clone());
    let meta = meta.map_or(
        serde_json::Value::Null,
        |m| serde_json::json!({ "url": db_urls.first(), "size": m.size, "buildId": m.build_id, "sha256": m.sha256 }),
    );
    let mut project_json = project.map_or_else(
        || serde_json::json!({}),
        |p| {
            serde_json::json!({
                "name": p.name,
                "description": p.description,
                "help": p.help,
                "helpDoc": p.help_doc,
                "docsIndex": p.docs_index,
                "docsDirs": p.docs_dirs,
            })
        },
    );
    if let Some(s) = source {
        project_json["sourceRepo"] = serde_json::json!(s.repo);
        project_json["sourceRev"] = serde_json::json!(s.rev);
    }
    if let Some(home) = project.and_then(|p| p.home.as_ref()) {
        project_json["home"] = serde_json::json!(home);
    }
    let project_json = if project.is_none() && source.is_none() {
        serde_json::Value::Null
    } else {
        project_json
    };
    let name = project.and_then(|p| p.name.as_deref()).unwrap_or("Project");
    // The first view reads these: fetch them with the app, in parallel.
    // the published collection manifest (explore_index.rs), which the navigation reads
    let manifest = build.map_or_else(String::new, |b| {
        format!(
            "<link rel=\"preload\" href=\"data/bootstrap.json?v={b}\" as=\"fetch\" crossorigin>\n"
        )
    });
    let preloads: String = manifest
        + &["bootstrap.json", "problems.json"]
            .iter()
            .filter(|f| data.contains(f))
            .map(|f| {
                format!(
                    "<link rel=\"preload\" href=\"{}/{f}\" as=\"fetch\" crossorigin>\n",
                    crate::project::explore_data::DATA_DIR
                )
            })
            .collect::<String>()
        + &format!("<link rel=\"preload\" href=\"{ASSETS_DIR}/legacy.js\" as=\"script\">");
    TEMPLATE
        .replace("__TITLE__", &html_escape(title))
        .replace("__NAME__", &html_escape(name))
        .replace(
            "__VFS_CHUNK__",
            &vfs_chunk.map_or_else(String::new, |n| n.to_string()),
        )
        .replace("__PRELOADS__", &preloads)
        .replace("__DB_URLS__", &script_json(&serde_json::json!(db_urls)))
        .replace("__DB_META__", &script_json(&meta))
        .replace("__PROJECT_META__", &script_json(&project_json))
}

/// The module map of the source links (`explore-data/source-meta.json`), or `null`.
pub fn source_meta_json(source: Option<&SourceMeta>) -> String {
    let v = source.map_or(
        serde_json::Value::Null,
        |s| serde_json::json!({ "repo": s.repo, "rev": s.rev, "modules": s.modules }),
    );
    serde_json::to_string(&v).expect("JSON value serializes")
}

/// Check that `dir` is absent or a directory this tool made (it has [`OWNED_MARKER`]); an
/// existing directory without it, a symlink or a file is refused and left untouched.
fn validate_owned_dir(dir: &Path) -> std::io::Result<bool> {
    let meta = match std::fs::symlink_metadata(dir) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e),
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!("{} exists and is not a directory", dir.display()),
        ));
    }
    match std::fs::symlink_metadata(dir.join(OWNED_MARKER)) {
        Ok(m) if m.is_file() && !m.file_type().is_symlink() => Ok(true),
        _ => Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!(
                "refusing to overwrite or adopt existing unmarked directory {}",
                dir.display()
            ),
        )),
    }
}

/// Replace the owned directory `dir` with `files` (paths relative to it).
fn write_owned_dir(dir: &Path, files: &[(String, Vec<u8>)]) -> std::io::Result<()> {
    if validate_owned_dir(dir)? {
        std::fs::remove_dir_all(dir)?;
    }
    std::fs::create_dir(dir)?;
    write_regular_file_bounded(dir, &dir.join(OWNED_MARKER), b"silmaril-explore\n")?;
    for (rel, bytes) in files {
        write_regular_file_bounded(dir, &dir.join(rel), bytes)?;
    }
    Ok(())
}

/// The page's files besides itself, next to `out_path`: `explore-assets/` (the shell, the view
/// runtime, the pinned libraries), `explore-data/` (`data`, and the source links' module map),
/// the service worker and the Mermaid bundle.
pub fn write_site(
    out_parent: &Path,
    out_path: &Path,
    source: Option<&SourceMeta>,
    data: &[(String, Vec<u8>)],
) -> std::io::Result<()> {
    let mut assets: Vec<(String, Vec<u8>)> = APP_ASSETS
        .iter()
        .chain(VENDOR_ASSETS)
        .map(|(n, b)| (n.to_string(), b.to_vec()))
        .collect();
    assets.push(("legacy.js".into(), script().into_bytes()));
    // A page opened from a file cannot fetch the whole-file sql.js WASM: a script carries it.
    let wasm = VENDOR_ASSETS
        .iter()
        .find(|(n, _)| *n == "vendor/sql.js/sql-wasm.wasm")
        .map(|(_, b)| *b)
        .expect("sql.js WASM is vendored");
    assets.push((
        "vendor/sql.js/sql-wasm.wasm.js".into(),
        format!(
            "window.__silmarilSqlJsWasm=\"{}\";\n",
            data_encoding::BASE64.encode(wasm)
        )
        .into_bytes(),
    ));
    write_owned_dir(&out_parent.join(ASSETS_DIR), &assets)?;
    let mut data_files: Vec<(String, Vec<u8>)> = data.to_vec();
    data_files.push((
        "source-meta.json".into(),
        source_meta_json(source).into_bytes(),
    ));
    write_owned_dir(
        &out_parent.join(crate::project::explore_data::DATA_DIR),
        &data_files,
    )?;
    write_regular_file_bounded(
        out_parent,
        &out_path.with_file_name(SERVICE_WORKER_NAME),
        SERVICE_WORKER.as_bytes(),
    )?;
    write_regular_file_bounded(
        out_parent,
        &out_path.with_file_name(MERMAID_BUNDLE_NAME),
        MERMAID_BUNDLE,
    )
}

/// `target` relative to the directory `from`, when both are relative paths without `..`.
pub fn relative_url(from: &Path, target: &Path) -> Option<String> {
    let plain = |p: &Path| {
        p.components()
            .filter(|c| !matches!(c, Component::CurDir))
            .map(|c| match c {
                Component::Normal(s) => s.to_str().map(String::from),
                _ => None,
            })
            .collect::<Option<Vec<String>>>()
    };
    let (from, target) = (plain(from)?, plain(target)?);
    let common = from.iter().zip(&target).take_while(|(a, b)| a == b).count();
    let mut parts = vec!["..".to_string(); from.len() - common];
    parts.extend(target[common..].iter().cloned());
    Some(parts.join("/"))
}

pub(super) fn ensure_no_symlink_ancestors(dir: &Path) -> std::io::Result<()> {
    let mut cur = std::path::PathBuf::new();
    for comp in dir.components() {
        match comp {
            Component::Prefix(_) | Component::RootDir | Component::CurDir => {
                cur.push(comp.as_os_str());
            }
            Component::ParentDir => {
                cur.push(comp.as_os_str());
                match std::fs::symlink_metadata(&cur) {
                    Ok(meta) if !meta.is_dir() => {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::InvalidInput,
                            format!("{} is not a directory", cur.display()),
                        ));
                    }
                    Ok(_) => {}
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
            Component::Normal(seg) => {
                cur.push(seg);
                match std::fs::symlink_metadata(&cur) {
                    Ok(meta) => {
                        if meta.file_type().is_symlink() {
                            return Err(std::io::Error::new(
                                std::io::ErrorKind::InvalidInput,
                                format!("refusing to traverse symlink {}", cur.display()),
                            ));
                        }
                        if !meta.is_dir() {
                            return Err(std::io::Error::new(
                                std::io::ErrorKind::AlreadyExists,
                                format!("{} is not a directory", cur.display()),
                            ));
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    Ok(())
}

/// Validate `out_path` before creating directories, staging docs, or writing explorer assets:
/// every existing ancestor of `out_parent` must be a real directory (not a symlink or file),
/// none of the generated explorer file destinations (`out_path`, `explore-sw.js`,
/// `explore-mermaid.js`) may be a symlink or existing directory, and if `<out_parent>/_docs`
/// already exists it must be our marked staging directory (likewise `explore-assets/` and
/// `explore-data/`).
pub fn preflight_explore_output(out_parent: &Path, out_path: &Path) -> std::io::Result<()> {
    if out_path.file_name().is_none() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("invalid output file path {}", out_path.display()),
        ));
    }
    ensure_no_symlink_ancestors(out_parent)?;
    let sw = out_path.with_file_name(SERVICE_WORKER_NAME);
    let mmd = out_path.with_file_name(MERMAID_BUNDLE_NAME);
    for asset in [out_path, sw.as_path(), mmd.as_path()] {
        let rel = asset.strip_prefix(out_parent).map_err(|_| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("{} is not under {}", asset.display(), out_parent.display()),
            )
        })?;
        if !matches!(
            rel.components().collect::<Vec<_>>()[..],
            [Component::Normal(_)]
        ) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("invalid output file path {}", asset.display()),
            ));
        }
        match std::fs::symlink_metadata(asset) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidInput,
                        format!("refusing to overwrite symlink {}", asset.display()),
                    ));
                }
                if meta.is_dir() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::IsADirectory,
                        format!("{} is a directory", asset.display()),
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
    }
    validate_staged_docs_dir(&out_parent.join("_docs"))?;
    validate_owned_dir(&out_parent.join(ASSETS_DIR))?;
    validate_owned_dir(&out_parent.join(crate::project::explore_data::DATA_DIR))?;
    Ok(())
}

/// Write `bytes` to `path` after verifying that neither `path` nor any existing ancestor of
/// `base_dir` or parent component inside `base_dir` is a symlink.
pub fn write_regular_file_bounded(
    base_dir: &Path,
    path: &Path,
    bytes: &[u8],
) -> std::io::Result<()> {
    let rel = path.strip_prefix(base_dir).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{} is not under {}", path.display(), base_dir.display()),
        )
    })?;
    ensure_no_symlink_ancestors(base_dir)?;
    let mut cur = base_dir.to_path_buf();
    let comps: Vec<_> = rel.components().collect();
    if comps.is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("invalid empty relative path for {}", path.display()),
        ));
    }
    for (i, comp) in comps.iter().enumerate() {
        let Component::Normal(seg) = comp else {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("invalid path component in {}", path.display()),
            ));
        };
        cur.push(seg);
        let is_last = i + 1 == comps.len();
        match std::fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidInput,
                        format!(
                            "refusing to overwrite or traverse symlink {}",
                            cur.display()
                        ),
                    ));
                }
                if is_last && meta.is_dir() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::IsADirectory,
                        format!("{} is a directory", cur.display()),
                    ));
                }
                if !is_last && !meta.is_dir() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::AlreadyExists,
                        format!("{} is not a directory", cur.display()),
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if !is_last {
                    std::fs::create_dir(&cur)?;
                }
            }
            Err(e) => return Err(e),
        }
    }
    std::fs::write(&cur, bytes)
}

const DOCS_STAGE_MARKER: &str = ".silmaril-explore-docs";
const MAX_RASTER_IMAGE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_RASTER_DIMENSION: u32 = 16_384;

/// Verify whether `<out_dir>/_docs` is absent (`Ok(false)`) or is our marked staging directory
/// (`Ok(true)`). If `<out_dir>/_docs` exists without our marker (or is a symlink or non-directory),
/// returns an error without adopting, marking, modifying, or deleting any existing user files.
fn validate_staged_docs_dir(out_docs: &Path) -> std::io::Result<bool> {
    let meta = match std::fs::symlink_metadata(out_docs) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e),
    };
    if meta.file_type().is_symlink() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "refusing to use symlinked docs output {}",
                out_docs.display()
            ),
        ));
    }
    if !meta.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!("{} exists and is not a directory", out_docs.display()),
        ));
    }
    let marker = out_docs.join(DOCS_STAGE_MARKER);
    let marker_meta = std::fs::symlink_metadata(&marker).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!(
                "refusing to overwrite or adopt existing unmarked directory {}",
                out_docs.display()
            ),
        )
    })?;
    if marker_meta.file_type().is_symlink() || !marker_meta.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "refusing to use invalid staging marker {}",
                marker.display()
            ),
        ));
    }
    Ok(true)
}

/// Clean a previous `<out_dir>/_docs` directory if and only if it carries our staging marker.
/// If `<out_dir>/_docs` does not exist, returns `Ok(())`.
/// If `<out_dir>/_docs` exists without our marker (or is a symlink or non-directory), returns an
/// error without adopting, marking, modifying, or deleting any existing user files.
fn clean_staged_docs_dir(out_docs: &Path) -> std::io::Result<()> {
    if validate_staged_docs_dir(out_docs)? {
        std::fs::remove_dir_all(out_docs)?;
    }
    Ok(())
}

#[derive(Debug)]
enum GitDocInventory {
    Tracked(std::collections::BTreeSet<std::path::PathBuf>),
    NotARepo,
}

/// Inspect whether `project_dir` is inside a Git repository and enumerate Git-tracked files under
/// `project_dir` (both `docs/` and any opt-in help path).
///
/// - When `project_dir` is inside a Git worktree (root or subdirectory), returns
///   `Ok(GitDocInventory::Tracked(set))`, which may be empty when no docs are tracked.
/// - When `project_dir` is not inside a Git repository (or the `git` binary is not installed),
///   returns `Ok(GitDocInventory::NotARepo)`.
/// - When `project_dir` is inside a Git repository (or `.git` is present) and `git` fails, returns
///   `Err(...)` so publication fails closed instead of falling back to a raw filesystem walk.
fn git_tracked_docs(project_dir: &Path) -> std::io::Result<GitDocInventory> {
    let has_git_marker = {
        let mut cur = Some(project_dir);
        let mut found = false;
        while let Some(d) = cur {
            if std::fs::symlink_metadata(d.join(".git")).is_ok() {
                found = true;
                break;
            }
            cur = d.parent();
        }
        found
    };

    let probe = match std::process::Command::new("git")
        .arg("-C")
        .arg(project_dir)
        .args(["rev-parse", "--is-inside-work-tree"])
        .output()
    {
        Ok(out) => out,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && !has_git_marker => {
            return Ok(GitDocInventory::NotARepo);
        }
        Err(e) => {
            return Err(std::io::Error::other(format!(
                "failed to run git in {}: {e}",
                project_dir.display()
            )));
        }
    };

    if !probe.status.success() {
        let stderr = String::from_utf8_lossy(&probe.stderr);
        let lower = stderr.to_ascii_lowercase();
        if !has_git_marker && lower.contains("not a git repository") {
            return Ok(GitDocInventory::NotARepo);
        }
        return Err(std::io::Error::other(format!(
            "git rev-parse failed in {}: {}",
            project_dir.display(),
            stderr.trim()
        )));
    }

    if String::from_utf8_lossy(&probe.stdout).trim() != "true" {
        return Err(std::io::Error::other(format!(
            "git worktree unavailable in {}",
            project_dir.display()
        )));
    }

    let ls = std::process::Command::new("git")
        .arg("-C")
        .arg(project_dir)
        .args(["ls-files", "-z", "--", "docs"])
        .output()
        .map_err(|e| {
            std::io::Error::other(format!(
                "failed to run git ls-files in {}: {e}",
                project_dir.display()
            ))
        })?;
    if !ls.status.success() {
        let stderr = String::from_utf8_lossy(&ls.stderr);
        return Err(std::io::Error::other(format!(
            "git ls-files failed in {}: {}",
            project_dir.display(),
            stderr.trim()
        )));
    }
    let raw = String::from_utf8(ls.stdout).map_err(|e| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("non-UTF-8 path in git ls-files output: {e}"),
        )
    })?;
    let files = raw
        .split('\0')
        .filter(|s| !s.is_empty())
        .map(|s| project_dir.join(s))
        .collect();
    Ok(GitDocInventory::Tracked(files))
}

fn png_crc32(chunk_type: &[u8], data: &[u8]) -> u32 {
    let mut crc: u32 = 0xffff_ffff;
    for &b in chunk_type.iter().chain(data.iter()) {
        crc ^= u32::from(b);
        for _ in 0..8 {
            if crc & 1 != 0 {
                crc = (crc >> 1) ^ 0xedb8_8320;
            } else {
                crc >>= 1;
            }
        }
    }
    !crc
}

fn validate_png(bytes: &[u8]) -> bool {
    const SIG: &[u8; 8] = b"\x89PNG\r\n\x1a\n";
    if bytes.len() < 33 || &bytes[..8] != SIG {
        return false;
    }
    let mut pos = 8usize;
    let mut saw_ihdr = false;
    let mut saw_idat = false;
    while pos < bytes.len() {
        if bytes.len() - pos < 12 {
            return false;
        }
        let len = u32::from_be_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]])
            as usize;
        let chunk_type = &bytes[pos + 4..pos + 8];
        if !chunk_type.iter().all(u8::is_ascii_alphabetic) {
            return false;
        }
        if bytes.len() - (pos + 8) < len + 4 {
            return false;
        }
        let data = &bytes[pos + 8..pos + 8 + len];
        let crc_start = pos + 8 + len;
        let expected_crc = u32::from_be_bytes([
            bytes[crc_start],
            bytes[crc_start + 1],
            bytes[crc_start + 2],
            bytes[crc_start + 3],
        ]);
        if png_crc32(chunk_type, data) != expected_crc {
            return false;
        }
        pos = crc_start + 4;
        if !saw_ihdr {
            if chunk_type != b"IHDR" || len != 13 {
                return false;
            }
            let width = u32::from_be_bytes([data[0], data[1], data[2], data[3]]);
            let height = u32::from_be_bytes([data[4], data[5], data[6], data[7]]);
            if width == 0
                || height == 0
                || width > MAX_RASTER_DIMENSION
                || height > MAX_RASTER_DIMENSION
            {
                return false;
            }
            let bit_depth = data[8];
            let color_type = data[9];
            let valid_depth = match color_type {
                0 => matches!(bit_depth, 1 | 2 | 4 | 8 | 16),
                2 | 4 | 6 => matches!(bit_depth, 8 | 16),
                3 => matches!(bit_depth, 1 | 2 | 4 | 8),
                _ => false,
            };
            if !valid_depth || data[10] != 0 || data[11] != 0 || data[12] > 1 {
                return false;
            }
            saw_ihdr = true;
        } else if chunk_type == b"IHDR" {
            return false;
        } else if chunk_type == b"IDAT" {
            if len > 0 {
                saw_idat = true;
            }
        } else if chunk_type == b"IEND" {
            return len == 0 && saw_idat && pos == bytes.len();
        }
    }
    false
}

fn validate_jpeg(bytes: &[u8]) -> bool {
    if bytes.len() < 20
        || bytes[0] != 0xFF
        || bytes[1] != 0xD8
        || bytes[2] != 0xFF
        || bytes[bytes.len() - 2] != 0xFF
        || bytes[bytes.len() - 1] != 0xD9
    {
        return false;
    }
    let mut pos = 2usize;
    let mut saw_sof = false;
    while pos < bytes.len() {
        if bytes[pos] != 0xFF {
            return false;
        }
        while pos < bytes.len() && bytes[pos] == 0xFF {
            pos += 1;
        }
        if pos >= bytes.len() {
            return false;
        }
        let marker = bytes[pos];
        pos += 1;
        if marker == 0x00 || marker == 0xD8 {
            return false;
        }
        if marker == 0xD9 {
            return saw_sof && pos == bytes.len();
        }
        if (0xD0..=0xD7).contains(&marker) || marker == 0x01 {
            continue;
        }
        if bytes.len() - pos < 2 {
            return false;
        }
        let seg_len = u16::from_be_bytes([bytes[pos], bytes[pos + 1]]) as usize;
        if seg_len < 2 || bytes.len() - pos < seg_len {
            return false;
        }
        let seg = &bytes[pos + 2..pos + seg_len];
        if matches!(
            marker,
            0xC0..=0xC3 | 0xC5..=0xC7 | 0xC9..=0xCB | 0xCD..=0xCF
        ) {
            if seg.len() < 6 {
                return false;
            }
            let precision = seg[0];
            let height = u32::from(u16::from_be_bytes([seg[1], seg[2]]));
            let width = u32::from(u16::from_be_bytes([seg[3], seg[4]]));
            let comps = seg[5];
            if precision == 0
                || width == 0
                || height == 0
                || width > MAX_RASTER_DIMENSION
                || height > MAX_RASTER_DIMENSION
                || !matches!(comps, 1 | 3 | 4)
            {
                return false;
            }
            saw_sof = true;
        }
        pos += seg_len;
        if marker == 0xDA {
            if !saw_sof {
                return false;
            }
            // Scan entropy-coded data up to EOI (0xFF 0xD9) or another valid marker.
            let mut scan = pos;
            let mut has_entropy = false;
            while scan + 1 < bytes.len() {
                if bytes[scan] != 0xFF {
                    has_entropy = true;
                    scan += 1;
                    continue;
                }
                let next = bytes[scan + 1];
                if next == 0x00 || (0xD0..=0xD7).contains(&next) {
                    has_entropy = true;
                    scan += 2;
                } else if next == 0xFF {
                    scan += 1;
                } else {
                    break;
                }
            }
            if !has_entropy {
                return false;
            }
            pos = scan;
        }
    }
    false
}

fn validate_gif(bytes: &[u8]) -> bool {
    if bytes.len() < 14
        || (!bytes.starts_with(b"GIF87a") && !bytes.starts_with(b"GIF89a"))
        || bytes[bytes.len() - 1] != 0x3B
    {
        return false;
    }
    let width = u32::from(u16::from_le_bytes([bytes[6], bytes[7]]));
    let height = u32::from(u16::from_le_bytes([bytes[8], bytes[9]]));
    if width == 0 || height == 0 || width > MAX_RASTER_DIMENSION || height > MAX_RASTER_DIMENSION {
        return false;
    }
    let packed = bytes[10];
    let mut pos = 13usize;
    if packed & 0x80 != 0 {
        let gct_entries = 1usize << ((packed & 0x07) + 1);
        let gct_bytes = gct_entries * 3;
        if bytes.len() - pos < gct_bytes {
            return false;
        }
        pos += gct_bytes;
    }
    let skip_sub_blocks = |mut p: usize| -> Option<usize> {
        loop {
            let sz = *bytes.get(p)? as usize;
            p += 1;
            if sz == 0 {
                return Some(p);
            }
            if bytes.len().checked_sub(p)? < sz {
                return None;
            }
            p += sz;
        }
    };
    let mut saw_image = false;
    while pos < bytes.len() {
        match bytes[pos] {
            0x21 => {
                if bytes.len() - pos < 2 {
                    return false;
                }
                pos = match skip_sub_blocks(pos + 2) {
                    Some(next) => next,
                    None => return false,
                };
            }
            0x2C => {
                if bytes.len() - pos < 11 {
                    return false;
                }
                let iw = u32::from(u16::from_le_bytes([bytes[pos + 5], bytes[pos + 6]]));
                let ih = u32::from(u16::from_le_bytes([bytes[pos + 7], bytes[pos + 8]]));
                if iw == 0 || ih == 0 || iw > MAX_RASTER_DIMENSION || ih > MAX_RASTER_DIMENSION {
                    return false;
                }
                let lpacked = bytes[pos + 9];
                pos += 10;
                if lpacked & 0x80 != 0 {
                    let lct_entries = 1usize << ((lpacked & 0x07) + 1);
                    let lct_bytes = lct_entries * 3;
                    if bytes.len() - pos < lct_bytes {
                        return false;
                    }
                    pos += lct_bytes;
                }
                let Some(&lzw_min) = bytes.get(pos) else {
                    return false;
                };
                if !(2..=12).contains(&lzw_min) {
                    return false;
                }
                let data_start = pos + 1;
                pos = match skip_sub_blocks(data_start) {
                    Some(next) if next > data_start + 1 => next,
                    _ => return false,
                };
                saw_image = true;
            }
            0x3B => {
                return saw_image && pos + 1 == bytes.len();
            }
            _ => return false,
        }
    }
    false
}

fn validate_webp(bytes: &[u8]) -> bool {
    if bytes.len() < 20 || &bytes[0..4] != b"RIFF" || &bytes[8..12] != b"WEBP" {
        return false;
    }
    let riff_size = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize;
    if riff_size + 8 != bytes.len() {
        return false;
    }
    let mut pos = 12usize;
    let mut saw_frame_header = false;
    while pos < bytes.len() {
        if bytes.len() - pos < 8 {
            return false;
        }
        let fourcc = &bytes[pos..pos + 4];
        let chunk_len = u32::from_le_bytes([
            bytes[pos + 4],
            bytes[pos + 5],
            bytes[pos + 6],
            bytes[pos + 7],
        ]) as usize;
        pos += 8;
        if bytes.len() - pos < chunk_len {
            return false;
        }
        let data = &bytes[pos..pos + chunk_len];
        if !saw_frame_header {
            let (w, h) = match fourcc {
                b"VP8 " => {
                    if data.len() < 10 || data[3] != 0x9D || data[4] != 0x01 || data[5] != 0x2A {
                        return false;
                    }
                    let w = u32::from(u16::from_le_bytes([data[6], data[7]]) & 0x3FFF);
                    let h = u32::from(u16::from_le_bytes([data[8], data[9]]) & 0x3FFF);
                    (w, h)
                }
                b"VP8L" => {
                    if data.len() < 5 || data[0] != 0x2F {
                        return false;
                    }
                    let bits = u32::from_le_bytes([data[1], data[2], data[3], data[4]]);
                    let w = (bits & 0x3FFF) + 1;
                    let h = ((bits >> 14) & 0x3FFF) + 1;
                    (w, h)
                }
                b"VP8X" => {
                    if data.len() != 10 {
                        return false;
                    }
                    let w = (u32::from(data[4])
                        | (u32::from(data[5]) << 8)
                        | (u32::from(data[6]) << 16))
                        + 1;
                    let h = (u32::from(data[7])
                        | (u32::from(data[8]) << 8)
                        | (u32::from(data[9]) << 16))
                        + 1;
                    (w, h)
                }
                _ => return false,
            };
            if w == 0 || h == 0 || w > MAX_RASTER_DIMENSION || h > MAX_RASTER_DIMENSION {
                return false;
            }
            saw_frame_header = true;
        }
        let padded = chunk_len + (chunk_len & 1);
        if bytes.len() - pos < padded {
            return false;
        }
        pos += padded;
    }
    saw_frame_header && pos == bytes.len()
}

/// Verify that `bytes` at `path` match the declared extension (`.md` is valid UTF-8; `.png`,
/// `.jpg`/`.jpeg`, `.gif`, `.webp` pass bounded structural and dimension validation).
fn valid_packaged_content(path: &Path, bytes: &[u8]) -> bool {
    let Some(ext) = path.extension().and_then(|x| x.to_str()) else {
        return false;
    };
    if ext.eq_ignore_ascii_case("md") {
        return std::str::from_utf8(bytes).is_ok();
    }
    if bytes.is_empty() || bytes.len() as u64 > MAX_RASTER_IMAGE_BYTES {
        return false;
    }
    match ext.to_ascii_lowercase().as_str() {
        "png" => validate_png(bytes),
        "jpg" | "jpeg" => validate_jpeg(bytes),
        "gif" => validate_gif(bytes),
        "webp" => validate_webp(bytes),
        _ => false,
    }
}

/// Package the project's Markdown guides and raster image assets from `docs/` into
/// `<out_dir>/_docs/`, returning `(docs_index, help_doc, docs_dirs)` relative to `<out_dir>/_docs/`.
///
/// Publication boundary:
/// - Only files inside `docs/` with constrained relative paths (no `.` or `..`, no hidden dot
///   segments, no symlinks anywhere along the path) and allowed extensions (`.md`, `.png`, `.jpg`,
///   `.jpeg`, `.gif`, `.webp`) whose file bytes validate against their extension are packaged.
/// - Raw `.svg` files are not packaged as standalone same-origin documents; inline Mermaid
///   diagrams render directly inside the explorer page.
/// - In a Git checkout (including a subdirectory of a Git worktree), only Git-tracked files under
///   `docs/` (including an explicit `help = "docs/…"` path in `silmaril.toml`, which must also be
///   Git-tracked) are included, so untracked/ignored local drafts are never published. If Git reports
///   zero tracked docs, the packaged inventory is empty (never falling back to a raw filesystem walk).
///   If Git fails inside a repository, publication fails closed. Outside any Git repository, `docs/`
///   is walked directly under the same symlink, dotfile, and content-validation guards.
/// - Output is staged into `<out_dir>/_docs/` (isolated from the source `docs/` directory even
///   when `--out` is in the project root). Any previously staged `_docs/` directory carrying our
///   staging marker is removed when docs are empty or disabled; an unmarked pre-existing `_docs`
///   is never adopted, marked, or deleted.
pub fn package_project_docs(
    project_dir: &Path,
    out_dir: &Path,
    extra_doc: Option<&str>,
) -> std::io::Result<(Option<String>, Option<String>, Vec<String>)> {
    ensure_no_symlink_ancestors(out_dir)?;
    let out_docs = out_dir.join("_docs");
    validate_staged_docs_dir(&out_docs)?;
    let Ok(canon_root) = std::fs::canonicalize(project_dir) else {
        clean_staged_docs_dir(&out_docs)?;
        return Ok((None, None, Vec::new()));
    };
    let docs_root = project_dir.join("docs");
    let Ok(docs_meta) = std::fs::symlink_metadata(&docs_root) else {
        clean_staged_docs_dir(&out_docs)?;
        return Ok((None, None, Vec::new()));
    };
    if docs_meta.file_type().is_symlink() || !docs_meta.is_dir() {
        clean_staged_docs_dir(&out_docs)?;
        return Ok((None, None, Vec::new()));
    }
    let Ok(canon_docs) = std::fs::canonicalize(&docs_root) else {
        clean_staged_docs_dir(&out_docs)?;
        return Ok((None, None, Vec::new()));
    };
    if !canon_docs.starts_with(&canon_root) {
        clean_staged_docs_dir(&out_docs)?;
        return Ok((None, None, Vec::new()));
    }
    if let Ok(canon_out) = std::fs::canonicalize(&out_docs)
        && canon_out == canon_docs
    {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "packaged docs output directory must not alias source docs/",
        ));
    }

    let allowed_ext = |p: &Path| {
        p.extension().and_then(|x| x.to_str()).is_some_and(|ext| {
            matches!(
                ext.to_ascii_lowercase().as_str(),
                "md" | "png" | "jpg" | "jpeg" | "gif" | "webp"
            )
        })
    };

    // Validate that `rel` under `docs_root` has no hidden segments, no symlinks along any
    // component, is a regular file with an allowed extension, and canonicalizes inside `canon_docs`.
    let valid_docs_file = |rel: &Path| -> Option<std::path::PathBuf> {
        let mut cur = docs_root.clone();
        let comps: Vec<_> = rel.components().collect();
        if comps.is_empty() {
            return None;
        }
        for (i, comp) in comps.iter().enumerate() {
            let Component::Normal(seg) = comp else {
                return None;
            };
            let s = seg.to_str()?;
            if s.is_empty() || s.starts_with('.') {
                return None;
            }
            cur.push(seg);
            let meta = std::fs::symlink_metadata(&cur).ok()?;
            if meta.file_type().is_symlink() {
                return None;
            }
            let is_last = i + 1 == comps.len();
            if is_last {
                if !meta.is_file() || !allowed_ext(&cur) {
                    return None;
                }
            } else if !meta.is_dir() {
                return None;
            }
        }
        let canon = std::fs::canonicalize(&cur).ok()?;
        canon.starts_with(&canon_docs).then_some(cur)
    };

    let mut to_copy: std::collections::BTreeSet<std::path::PathBuf> =
        std::collections::BTreeSet::new();
    let tracked_inventory = match git_tracked_docs(project_dir)? {
        GitDocInventory::Tracked(tracked) => {
            for p in &tracked {
                if let Ok(rel) = p.strip_prefix(&docs_root)
                    && let Some(valid) = valid_docs_file(rel)
                {
                    to_copy.insert(valid);
                }
            }
            Some(tracked)
        }
        GitDocInventory::NotARepo => {
            fn walk_docs(
                dir: &Path,
                docs_root: &Path,
                valid_docs_file: &dyn Fn(&Path) -> Option<std::path::PathBuf>,
                out: &mut std::collections::BTreeSet<std::path::PathBuf>,
            ) {
                let Ok(rd) = std::fs::read_dir(dir) else {
                    return;
                };
                for e in rd.flatten() {
                    if e.file_name().to_string_lossy().starts_with('.') {
                        continue;
                    }
                    let p = e.path();
                    let Ok(meta) = std::fs::symlink_metadata(&p) else {
                        continue;
                    };
                    if meta.file_type().is_symlink() {
                        continue;
                    }
                    if meta.is_dir() {
                        walk_docs(&p, docs_root, valid_docs_file, out);
                    } else if meta.is_file()
                        && let Ok(rel) = p.strip_prefix(docs_root)
                        && let Some(valid) = valid_docs_file(rel)
                    {
                        out.insert(valid);
                    }
                }
            }
            walk_docs(&docs_root, &docs_root, &valid_docs_file, &mut to_copy);
            None
        }
    };

    let mut help_doc_candidate: Option<(std::path::PathBuf, String)> = None;
    if let Some(h) = extra_doc {
        let trimmed = h.trim();
        let rel_under_docs = trimmed.strip_prefix("docs/").unwrap_or(trimmed);
        if Path::new(rel_under_docs)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
            && let Some(valid) = valid_docs_file(Path::new(rel_under_docs))
            && tracked_inventory
                .as_ref()
                .is_none_or(|tracked| tracked.contains(&valid))
            && let Ok(rel) = valid.strip_prefix(&docs_root)
        {
            let norm = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            to_copy.insert(valid.clone());
            help_doc_candidate = Some((valid, norm));
        }
    }

    let mut validated_files: Vec<(std::path::PathBuf, String, Vec<u8>)> = Vec::new();
    for src in &to_copy {
        let Ok(rel) = src.strip_prefix(&docs_root) else {
            continue;
        };
        let bytes = std::fs::read(src)?;
        if !valid_packaged_content(src, &bytes) {
            continue;
        }
        let rel_str = rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
        validated_files.push((rel.to_path_buf(), rel_str, bytes));
    }

    let help_doc_rel = help_doc_candidate.and_then(|(valid_path, norm)| {
        validated_files
            .iter()
            .any(|(rel, _, _)| docs_root.join(rel) == valid_path)
            .then_some(norm)
    });

    if validated_files.is_empty() {
        clean_staged_docs_dir(&out_docs)?;
        return Ok((None, None, Vec::new()));
    }

    clean_staged_docs_dir(&out_docs)?;
    std::fs::create_dir(&out_docs)?;
    write_regular_file_bounded(
        &out_docs,
        &out_docs.join(DOCS_STAGE_MARKER),
        b"silmaril-explore-docs\n",
    )?;

    let mut packaged_rel: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut readme_dirs: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for (rel, rel_str, bytes) in &validated_files {
        let dst = out_docs.join(rel);
        write_regular_file_bounded(&out_docs, &dst, bytes)?;
        if rel.file_name().is_some_and(|n| n == "README.md")
            && let Some(parent) = rel.parent()
        {
            let dir_str = parent
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            readme_dirs.insert(dir_str);
        }
        packaged_rel.insert(rel_str.clone());
    }

    let index_rel = if packaged_rel.contains("projects/README.md") {
        Some("projects/README.md".to_string())
    } else if packaged_rel.contains("README.md") {
        Some("README.md".to_string())
    } else {
        None
    };

    Ok((index_rel, help_doc_rel, readme_dirs.into_iter().collect()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relative_urls() {
        let r = |a: &str, b: &str| relative_url(Path::new(a), Path::new(b));
        assert_eq!(
            r("silmaril", ".lake/silmaril/project.sqlite").as_deref(),
            Some("../.lake/silmaril/project.sqlite")
        );
        assert_eq!(r("", "x/y.sqlite").as_deref(), Some("x/y.sqlite"));
        assert_eq!(r("a/b", "a/c").as_deref(), Some("../c"));
        assert_eq!(r("/abs", "x"), None);
    }

    /// Every table and view the database has is documented on the page's Schema tab.
    #[test]
    fn every_table_has_a_note() {
        let all = script();
        let start = all.find("const TABLE_DOCS = {").expect("TABLE_DOCS");
        let docs = &all[start..start + all[start..].find("\n};").expect("end")];
        let mut names: Vec<&str> = crate::project::schema::tables()
            .iter()
            .map(|t| t.name)
            .collect();
        for v in crate::project::schema::VIEWS {
            let v = v.trim_start_matches("CREATE VIEW ");
            names.push(&v[..v.find(' ').unwrap_or(v.len())]);
        }
        for n in names {
            assert!(
                docs.contains(&format!("\n  {n}: ")),
                "no TABLE_DOCS entry for {n}"
            );
        }
    }

    /// The bundled script can sit in one `<script>` element: no file closes it or holds a
    /// placeholder, `main.js` comes last, and every view id is registered once.
    #[test]
    fn script_bundles() {
        for (name, text) in SCRIPTS {
            let lower = text.to_ascii_lowercase();
            assert!(!lower.contains("</script"), "{name} contains </script");
            assert!(!lower.contains("<!--"), "{name} contains <!--");
            for p in [
                "__TITLE__",
                "__NAME__",
                "__VFS_CHUNK__",
                "__PRELOADS__",
                "__DB_URLS__",
                "__DB_META__",
                "__PROJECT_META__",
            ] {
                assert!(!text.contains(p), "{name} contains {p}");
            }
        }
        assert_eq!(SCRIPTS.last().map(|s| s.0), Some("main.js"));
        let all = script();
        let mut ids: Vec<&str> = all
            .match_indices("registerView({ id: \"")
            .map(|(i, m)| {
                let rest = &all[i + m.len()..];
                &rest[..rest.find('"').expect("id ends")]
            })
            .collect();
        let n = ids.len();
        ids.sort_unstable();
        ids.dedup();
        assert_eq!(ids.len(), n, "a view id is registered twice");
        // the shell draws these itself (explore-app views/*.tsx); the runtime registers the rest,
        // including the problem page for databases without explore-data/
        for native in [
            "summary",
            "statuses",
            "browse",
            "problems",
            "lean-instances",
            "sql",
        ] {
            assert!(!ids.contains(&native), "{native} is the shell's view");
        }
        assert!(ids.contains(&"problem") && ids.contains(&"schema") && ids.contains(&"graph"));
        assert!(all.starts_with("\"use strict\";"));
        assert!(all.contains("// ===== explore/main.js ====="));
        let p = page("t", &["project.sqlite".into()], None, None, None, None);
        // the page loads the shell and the runtime from next to itself, and nothing from elsewhere
        assert!(
            p.contains(r#"src="explore-assets/app.js""#)
                && p.contains(r#"href="explore-assets/legacy.js""#)
        );
        assert!(!p.contains("https://") && !p.contains("__"), "{p}");
        let d = page_with_data("t", &[], None, None, None, None, &["bootstrap.json"]);
        assert!(
            d.contains(r#"href="explore-data/bootstrap.json""#) && !d.contains("problems.json")
        );
    }

    /// `explore-assets/` and `explore-data/` are replaced on every run, but only when this tool
    /// made them: an unmarked directory of the same name is refused and left as it is.
    #[test]
    fn site_directories_are_owned() {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("index.html");
        write_site(
            dir.path(),
            &out,
            None,
            &[("bootstrap.json".into(), b"{}".to_vec())],
        )
        .unwrap();
        let assets = dir.path().join(ASSETS_DIR);
        for (name, bytes) in APP_ASSETS.iter().chain(VENDOR_ASSETS) {
            assert_eq!(&std::fs::read(assets.join(name)).unwrap(), bytes, "{name}");
        }
        assert!(
            std::fs::read_to_string(assets.join("legacy.js"))
                .unwrap()
                .contains("explore/main.js")
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join("explore-data/source-meta.json")).unwrap(),
            "null"
        );
        // a second run replaces stale files
        std::fs::write(dir.path().join("explore-data/stale.json"), "x").unwrap();
        write_site(dir.path(), &out, None, &[]).unwrap();
        assert!(!dir.path().join("explore-data/stale.json").exists());
        assert!(
            dir.path().join("explore-sw.js").is_file()
                && dir.path().join("explore-mermaid.js").is_file()
        );
        // an unmarked directory is never adopted
        let other = tempfile::tempdir().unwrap();
        std::fs::create_dir(other.path().join(ASSETS_DIR)).unwrap();
        std::fs::write(other.path().join(ASSETS_DIR).join("mine.txt"), "keep").unwrap();
        assert!(preflight_explore_output(other.path(), &other.path().join("index.html")).is_err());
        assert!(write_site(other.path(), &other.path().join("index.html"), None, &[]).is_err());
        assert_eq!(
            std::fs::read_to_string(other.path().join(ASSETS_DIR).join("mine.txt")).unwrap(),
            "keep"
        );
    }

    /// The service worker and the VFS use the same strong validator and cache tag.
    #[test]
    fn one_version_contract() {
        let def = |text: &str, name: &str| {
            let start = text.find(&format!("function {name}(")).expect("function");
            text[start..start + text[start..].find("\n}").expect("end")].to_string()
        };
        let transport = include_str!("explore/vfs-transport.js");
        for name in ["strongETag", "versionOf"] {
            assert_eq!(def(transport, name), def(SERVICE_WORKER, name));
        }
    }

    #[test]
    fn home_link_accepts_paths_and_https() {
        for good in [
            "/",
            "../",
            "./index.html",
            "landing.html?a=b#top",
            "https://example.org:8443/a#b",
        ] {
            assert_eq!(home_href(good).unwrap(), good);
        }
        for bad in [
            "",
            "javascript:alert(1)",
            "java\tscript:alert(1)",
            "data:text/html,hello",
            "http://example.org",
            "//example.org",
            "/\\example.org",
            " https://example.org",
            "https:///example.org",
        ] {
            assert!(home_href(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn source_meta() {
        assert!(source_repo_ok("https://github.com/hiloopai/silmaril-lean"));
        for bad in [
            "http://github.com/a/b",
            "https://github.com/a",
            "https://github.com/a/b/c",
            "https://github.com/../b",
            "https://github.com/a/b\"",
            "https://example.com/a/b",
        ] {
            assert!(!source_repo_ok(bad), "{bad}");
        }
        assert!(source_rev_ok("dc6b6e6a"));
        assert!(!source_rev_ok("main") && !source_rev_ok("abc"));
        let s = SourceMeta {
            repo: "https://github.com/a/b".into(),
            rev: "0123456789abcdef".into(),
            modules: [("M.N".to_string(), "x/</script>.lean".to_string())].into(),
        };
        let p = page("t", &[], None, None, Some(&s), None);
        assert!(p.contains(r#""sourceRev":"0123456789abcdef""#));
        assert!(!p.contains("x/</script>") && !p.contains("x/\\u003c/script"));
        let m = source_meta_json(Some(&s));
        assert!(
            m.contains(r#""rev":"0123456789abcdef""#) && m.contains(r#""M.N":"x/</script>.lean""#)
        );
    }

    #[test]
    fn page_escapes_title_and_urls() {
        let p = page(
            "a<b",
            &["../x/</script>.sqlite".into(), "project.sqlite".into()],
            Some(65_536),
            Some(&DbMeta {
                build_id: None,
                size: 3,
                sha256: "ab".into(),
            }),
            None,
            None,
        );
        assert!(p.contains(r#"data-vfs-chunk="65536""#));
        assert!(p.contains(r#""size":3"#));
        assert!(p.contains("<title>a&lt;b</title>"));
        assert!(!p.contains("x/</script>"));
        assert!(p.contains(r#"["../x/\u003c/script\u003e.sqlite","project.sqlite"]"#));
        assert!(
            !p.contains("__DB_URLS__")
                && !p.contains("__TITLE__")
                && !p.contains("__PROJECT_META__")
        );
    }

    const TINY_PNG: &[u8] = &[
        0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A, 0x00, 0x00, 0x00, 0x0D, 0x49, 0x48, 0x44,
        0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1F,
        0x15, 0xC4, 0x89, 0x00, 0x00, 0x00, 0x0D, 0x49, 0x44, 0x41, 0x54, 0x78, 0x9C, 0x63, 0xF8,
        0xCF, 0xC0, 0xF0, 0x1F, 0x00, 0x05, 0x00, 0x01, 0xFF, 0x89, 0x99, 0x3D, 0x1D, 0x00, 0x00,
        0x00, 0x00, 0x49, 0x45, 0x4E, 0x44, 0xAE, 0x42, 0x60, 0x82,
    ];
    const TINY_JPEG: &[u8] = &[
        0xFF, 0xD8, 0xFF, 0xC0, 0x00, 0x0B, 0x08, 0x00, 0x01, 0x00, 0x01, 0x01, 0x01, 0x11, 0x00,
        0xFF, 0xDA, 0x00, 0x08, 0x01, 0x01, 0x00, 0x00, 0x3F, 0x00, 0xD2, 0xCF, 0x20, 0xFF, 0xD9,
    ];
    const TINY_GIF: &[u8] = &[
        0x47, 0x49, 0x46, 0x38, 0x39, 0x61, 0x01, 0x00, 0x01, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00,
        0x00, 0xFF, 0xFF, 0xFF, 0x2C, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x02,
        0x02, 0x44, 0x01, 0x00, 0x3B,
    ];
    const TINY_WEBP: &[u8] = &[
        0x52, 0x49, 0x46, 0x46, 0x14, 0x00, 0x00, 0x00, 0x57, 0x45, 0x42, 0x50, 0x56, 0x50, 0x38,
        0x4C, 0x08, 0x00, 0x00, 0x00, 0x2F, 0x00, 0x00, 0x00, 0x00, 0x88, 0x88, 0x08,
    ];

    #[test]
    fn package_project_docs_copies_markdown_and_blocks_escapes() {
        let proj = tempfile::tempdir().unwrap();
        let out = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(proj.path().join("docs/projects/compilers/rvsdg")).unwrap();
        std::fs::write(
            proj.path().join("docs/projects/README.md"),
            "# Index\n[RVSDG](compilers/rvsdg/overview.md)\n[Root](../../README.md)\n[Escape](../../../secret.md)\n",
        )
        .unwrap();
        std::fs::write(
            proj.path()
                .join("docs/projects/compilers/rvsdg/overview.md"),
            "# RVSDG\n",
        )
        .unwrap();
        std::fs::write(proj.path().join("docs/projects/arch.png"), TINY_PNG).unwrap();
        std::fs::write(proj.path().join("docs/projects/photo.jpg"), TINY_JPEG).unwrap();
        std::fs::write(proj.path().join("docs/projects/anim.gif"), TINY_GIF).unwrap();
        std::fs::write(proj.path().join("docs/projects/icon.webp"), TINY_WEBP).unwrap();
        std::fs::write(
            proj.path().join("docs/projects/raw.svg"),
            "<svg xmlns=\"http://www.w3.org/2000/svg\"></svg>",
        )
        .unwrap();
        std::fs::write(proj.path().join("README.md"), "# Repo root\n").unwrap();
        std::fs::write(proj.path().join("docs/help.md"), "# Custom help\n").unwrap();
        std::fs::write(proj.path().join("docs/.hidden.md"), "# Hidden\n").unwrap();

        let (idx, help, dirs) =
            package_project_docs(proj.path(), out.path(), Some("docs/help.md")).unwrap();
        assert_eq!(idx.as_deref(), Some("projects/README.md"));
        assert_eq!(help.as_deref(), Some("help.md"));
        assert_eq!(dirs, vec!["projects".to_string()]);
        assert!(out.path().join("_docs/projects/README.md").is_file());
        assert!(
            out.path()
                .join("_docs/projects/compilers/rvsdg/overview.md")
                .is_file()
        );
        assert!(out.path().join("_docs/projects/arch.png").is_file());
        assert!(out.path().join("_docs/projects/photo.jpg").is_file());
        assert!(out.path().join("_docs/projects/anim.gif").is_file());
        assert!(out.path().join("_docs/projects/icon.webp").is_file());
        assert!(
            !out.path().join("_docs/projects/raw.svg").exists(),
            "raw SVG must not be packaged as a standalone document"
        );
        assert!(
            !out.path().join("_docs/.hidden.md").exists(),
            "hidden files must not be packaged"
        );
        assert!(
            !out.path().join("_docs/_repo").exists(),
            "files outside docs/ must not be crawled into _docs/"
        );
        assert!(out.path().join("_docs/help.md").is_file());

        // Stale files in _docs/ are removed on the next run, while source docs/ is untouched when
        // out_dir is the project root itself.
        std::fs::write(out.path().join("_docs/projects/stale.md"), "# Stale\n").unwrap();
        let (_, _, _) = package_project_docs(proj.path(), out.path(), None).unwrap();
        assert!(!out.path().join("_docs/projects/stale.md").exists());

        // Root output (`--out explore.html` inside `proj`) isolates `_docs/` from `docs/`.
        let (root_idx, _, _) = package_project_docs(proj.path(), proj.path(), None).unwrap();
        assert_eq!(root_idx.as_deref(), Some("projects/README.md"));
        assert!(proj.path().join("docs/projects/README.md").is_file());
        assert!(proj.path().join("_docs/projects/README.md").is_file());

        // Symlinked output files and symlinked ancestor directories are refused before any
        // docs staging write or removal touches outside the chosen output.
        let target = proj.path().join("victim.txt");
        std::fs::write(&target, "keep").unwrap();
        let sym_out = out.path().join("sym-explore.html");
        std::os::unix::fs::symlink(&target, &sym_out).unwrap();
        assert!(
            write_regular_file_bounded(out.path(), &sym_out, b"overwrite").is_err(),
            "symlinked --out must be refused"
        );
        assert!(
            preflight_explore_output(out.path(), &sym_out).is_err(),
            "preflight must refuse symlinked output file"
        );
        assert_eq!(std::fs::read_to_string(&target).unwrap(), "keep");

        let external_dir = tempfile::tempdir().unwrap();
        let sym_parent = out.path().join("linked-out");
        std::os::unix::fs::symlink(external_dir.path(), &sym_parent).unwrap();
        let nested_under_sym = sym_parent.join("sub");
        assert!(
            preflight_explore_output(&nested_under_sym, &nested_under_sym.join("explore.html"))
                .is_err(),
            "preflight must refuse symlinked ancestor directory"
        );
        assert!(
            package_project_docs(proj.path(), &nested_under_sym, None).is_err(),
            "package_project_docs must refuse symlinked ancestor directory"
        );
        assert!(
            !external_dir.path().join("sub").exists()
                && !external_dir.path().join("_docs").exists(),
            "symlinked ancestor target must not be modified"
        );
    }

    #[test]
    fn git_empty_tracked_docs_and_git_failures_never_walk_filesystem() {
        // 1. A Git repository (and a subdirectory project inside a Git worktree) where docs/
        //    has only untracked files (and an untracked opt-in help doc): `git ls-files` succeeds
        //    with empty stdout, which must produce an empty inventory without walking untracked docs.
        let repo = tempfile::tempdir().unwrap();
        let out = tempfile::tempdir().unwrap();
        let status = std::process::Command::new("git")
            .args(["init", "-q"])
            .current_dir(repo.path())
            .status()
            .unwrap();
        assert!(status.success());
        std::fs::create_dir_all(repo.path().join("docs/projects")).unwrap();
        std::fs::write(
            repo.path().join("docs/projects/README.md"),
            "# Untracked draft\n",
        )
        .unwrap();
        std::fs::write(
            repo.path().join("docs/untracked-help.md"),
            "# Untracked help\n",
        )
        .unwrap();

        let (idx, help, dirs) =
            package_project_docs(repo.path(), out.path(), Some("docs/untracked-help.md")).unwrap();
        assert_eq!(idx, None);
        assert_eq!(help, None);
        assert!(dirs.is_empty());
        assert!(
            !out.path().join("_docs").exists(),
            "untracked docs in a Git repo must not be staged"
        );

        // Subdirectory project inside the same Git repo with untracked docs: also empty inventory.
        let sub = repo.path().join("subproject");
        std::fs::create_dir_all(sub.join("docs/projects")).unwrap();
        std::fs::write(sub.join("docs/projects/README.md"), "# Sub untracked\n").unwrap();
        std::fs::write(sub.join("docs/help.md"), "# Sub help untracked\n").unwrap();
        let (sub_idx, sub_help, sub_dirs) =
            package_project_docs(&sub, out.path(), Some("docs/help.md")).unwrap();
        assert_eq!(sub_idx, None);
        assert_eq!(sub_help, None);
        assert!(sub_dirs.is_empty());
        assert!(!out.path().join("_docs").exists());

        // Track only the subdirectory help doc in Git (`git add`), verify only the tracked file is packaged.
        let add_ok = std::process::Command::new("git")
            .args(["add", "subproject/docs/help.md"])
            .current_dir(repo.path())
            .status()
            .unwrap();
        assert!(add_ok.success());
        let (sub_idx2, sub_help2, _) =
            package_project_docs(&sub, out.path(), Some("docs/help.md")).unwrap();
        assert_eq!(sub_idx2, None);
        assert_eq!(sub_help2.as_deref(), Some("help.md"));
        assert!(out.path().join("_docs/help.md").is_file());
        assert!(!out.path().join("_docs/projects/README.md").exists());

        // 2. When a Git repo has a broken `.git` or corrupt index, `package_project_docs` fails
        //    closed with `Err` rather than falling back to a raw filesystem walk.
        std::fs::write(repo.path().join(".git/index"), b"corrupt-git-index").unwrap();
        let err = package_project_docs(&sub, out.path(), Some("docs/help.md"));
        assert!(
            err.is_err(),
            "corrupt Git index inside worktree must fail closed"
        );

        let broken_git = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(broken_git.path().join("docs")).unwrap();
        std::fs::write(broken_git.path().join("docs/README.md"), "# Secret\n").unwrap();
        std::fs::write(
            broken_git.path().join(".git"),
            "gitdir: /nonexistent/gitdir\n",
        )
        .unwrap();
        let out_broken = tempfile::tempdir().unwrap();
        assert!(
            package_project_docs(broken_git.path(), out_broken.path(), None).is_err(),
            "broken .git pointer must fail closed instead of walking filesystem"
        );
        assert!(!out_broken.path().join("_docs").exists());
    }

    #[test]
    fn rebuild_after_last_doc_removal_cleans_staged_docs_and_unmarked_docs_are_never_touched() {
        let proj = tempfile::tempdir().unwrap();
        let out = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(proj.path().join("docs/projects")).unwrap();
        std::fs::write(proj.path().join("docs/projects/README.md"), "# Initial\n").unwrap();

        // First build stages `_docs/` with marker.
        let (idx, _, _) = package_project_docs(proj.path(), out.path(), None).unwrap();
        assert_eq!(idx.as_deref(), Some("projects/README.md"));
        assert!(out.path().join("_docs/projects/README.md").is_file());
        assert!(out.path().join("_docs").join(DOCS_STAGE_MARKER).is_file());

        // Remove the last doc from `docs/` and rebuild to the same `out` destination:
        // previously staged `_docs/` must be removed completely.
        std::fs::remove_file(proj.path().join("docs/projects/README.md")).unwrap();
        let (idx_after, help_after, dirs_after) =
            package_project_docs(proj.path(), out.path(), None).unwrap();
        assert_eq!(idx_after, None);
        assert_eq!(help_after, None);
        assert!(dirs_after.is_empty());
        assert!(
            !out.path().join("_docs").exists(),
            "staged _docs/ must be removed when the last doc is deleted"
        );

        // Re-stage docs, then remove the entire `docs/` directory and rebuild to the same `out`:
        // staged `_docs/` must again be removed.
        std::fs::write(proj.path().join("docs/projects/README.md"), "# Restored\n").unwrap();
        assert!(
            package_project_docs(proj.path(), out.path(), None)
                .unwrap()
                .0
                .is_some()
        );
        assert!(out.path().join("_docs/projects/README.md").is_file());
        std::fs::remove_dir_all(proj.path().join("docs")).unwrap();
        let (idx_nodocs, _, _) = package_project_docs(proj.path(), out.path(), None).unwrap();
        assert_eq!(idx_nodocs, None);
        assert!(
            !out.path().join("_docs").exists(),
            "staged _docs/ must be removed when docs/ directory is absent"
        );

        // Pre-existing unmarked `_docs` directory with user files: across repeated calls (both
        // when docs are present and when docs are empty), it must never be adopted, marked, or deleted.
        std::fs::create_dir_all(proj.path().join("docs/projects")).unwrap();
        std::fs::write(proj.path().join("docs/projects/README.md"), "# Guide\n").unwrap();
        let user_docs = out.path().join("_docs");
        std::fs::create_dir_all(&user_docs).unwrap();
        let user_file = user_docs.join("user-note.txt");
        std::fs::write(&user_file, "user-owned content").unwrap();

        for _ in 0..3 {
            let res = package_project_docs(proj.path(), out.path(), None);
            assert!(
                res.is_err(),
                "unmarked _docs directory must be refused with a clear error"
            );
            assert!(
                !user_docs.join(DOCS_STAGE_MARKER).exists(),
                "unmarked _docs must never receive a staging marker"
            );
            assert_eq!(
                std::fs::read_to_string(&user_file).unwrap(),
                "user-owned content",
                "user-owned file in unmarked _docs must remain untouched"
            );
            assert!(
                !user_docs.join("projects/README.md").exists(),
                "packaged docs must not be written into unmarked _docs"
            );
        }
    }

    #[test]
    fn raster_images_require_valid_content_matching_extension() {
        let proj = tempfile::tempdir().unwrap();
        let out = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(proj.path().join("docs/projects")).unwrap();
        std::fs::write(proj.path().join("docs/projects/README.md"), "# Images\n").unwrap();

        // Valid raster fixtures (including a PNG with a zero-length IDAT chunk intermixed with a
        // normal nonempty IDAT chunk, as permitted by the PNG specification).
        let empty_idat_crc = png_crc32(b"IDAT", &[]).to_be_bytes();
        let mut png_with_empty_idat = Vec::from(&TINY_PNG[..33]);
        png_with_empty_idat.extend_from_slice(&0u32.to_be_bytes());
        png_with_empty_idat.extend_from_slice(b"IDAT");
        png_with_empty_idat.extend_from_slice(&empty_idat_crc);
        png_with_empty_idat.extend_from_slice(&TINY_PNG[33..]);

        // A PNG whose only IDAT chunk is zero-length has no aggregate IDAT data and must fail.
        let mut png_only_empty_idat = Vec::from(&TINY_PNG[..33]);
        png_only_empty_idat.extend_from_slice(&0u32.to_be_bytes());
        png_only_empty_idat.extend_from_slice(b"IDAT");
        png_only_empty_idat.extend_from_slice(&empty_idat_crc);
        png_only_empty_idat.extend_from_slice(&TINY_PNG[TINY_PNG.len() - 12..]);

        std::fs::write(proj.path().join("docs/projects/ok.png"), TINY_PNG).unwrap();
        std::fs::write(
            proj.path()
                .join("docs/projects/ok-intermixed-empty-idat.png"),
            &png_with_empty_idat,
        )
        .unwrap();
        std::fs::write(proj.path().join("docs/projects/ok.jpg"), TINY_JPEG).unwrap();
        std::fs::write(proj.path().join("docs/projects/ok.jpeg"), TINY_JPEG).unwrap();
        std::fs::write(proj.path().join("docs/projects/ok.gif"), TINY_GIF).unwrap();
        std::fs::write(proj.path().join("docs/projects/ok.webp"), TINY_WEBP).unwrap();

        // Benign invalid / mismatched fixtures: HTML/SVG text with .png/.jpg/.gif/.webp suffix,
        // truncated headers, zero-only IDAT PNG, and extension mismatch (PNG bytes named .jpg).
        std::fs::write(
            proj.path().join("docs/projects/only-empty-idat.png"),
            &png_only_empty_idat,
        )
        .unwrap();
        std::fs::write(
            proj.path().join("docs/projects/html-as-png.png"),
            b"<!doctype html><html><body>not a png</body></html>",
        )
        .unwrap();
        std::fs::write(
            proj.path().join("docs/projects/svg-as-gif.gif"),
            b"<svg xmlns=\"http://www.w3.org/2000/svg\"></svg>",
        )
        .unwrap();
        std::fs::write(
            proj.path().join("docs/projects/trunc.png"),
            b"\x89PNG\r\n\x1a\n",
        )
        .unwrap();
        std::fs::write(proj.path().join("docs/projects/png-as-jpg.jpg"), TINY_PNG).unwrap();
        std::fs::write(
            proj.path().join("docs/projects/jpg-as-webp.webp"),
            TINY_JPEG,
        )
        .unwrap();
        std::fs::write(
            proj.path().join("docs/projects/binary-as-md.md"),
            b"\xFF\xFE\x00\x80invalid-utf8",
        )
        .unwrap();

        let (idx, _, _) = package_project_docs(proj.path(), out.path(), None).unwrap();
        assert_eq!(idx.as_deref(), Some("projects/README.md"));
        for good in [
            "ok.png",
            "ok-intermixed-empty-idat.png",
            "ok.jpg",
            "ok.jpeg",
            "ok.gif",
            "ok.webp",
        ] {
            assert!(
                out.path().join("_docs/projects").join(good).is_file(),
                "expected valid raster image {good} to be packaged"
            );
        }
        for bad in [
            "only-empty-idat.png",
            "html-as-png.png",
            "svg-as-gif.gif",
            "trunc.png",
            "png-as-jpg.jpg",
            "jpg-as-webp.webp",
            "binary-as-md.md",
        ] {
            assert!(
                !out.path().join("_docs/projects").join(bad).exists(),
                "expected invalid/mismatched file {bad} to be rejected"
            );
        }
    }
}
