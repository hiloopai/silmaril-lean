# Silmaril News

From the checkout root, run with Git and Python 3.9+.

```sh
python3 tools/code-feed/server.py
```

Open [localhost:5173](http://localhost:5173). Use --port to change ports.
Scroll for more, shuffle for a new order, or click a declaration to see its
highlighted lines in the full file. ▲ saves the snippet in this browser.
Saved entries reference Git blobs and disappear if those blobs leave the catalog.

The server pins HEAD at startup. Restart to pick up commits. It mixes regions
and samples one multiline declaration per eligible Lean blob under Silmaril and
tools. Excerpts and highlighting use heuristics, so declarations may be partial.
It skips large files, common generated paths and some credential patterns.
These filters cannot guarantee that committed code contains no sensitive data.

Keep this tool private. It binds to loopback by default and has no authentication.
Only use --preview-host HOST in an isolated sandbox behind an authenticated
private proxy. This option listens on all IPv4 interfaces and adds HOST to the
accepted hostnames. The app needs no external assets or build step.

With the default server running, Node.js, Playwright and its Chromium installed,
run `node tools/code-feed/smoke.cjs` from the checkout root. For a global
Playwright installation, prefix the command with `NODE_PATH=$(npm root -g)`.
