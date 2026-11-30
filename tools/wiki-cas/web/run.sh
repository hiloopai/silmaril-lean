#!/bin/sh
# Verify a P10 wiki store in headless Chromium: run.sh <store-dir> <out-dir>.
#
# Builds wiki_web.wasm (web/build-wasm.sh, as checker/build-wasm.sh builds checkers), stages the
# page, the module, the store's blocks/ and evidence.json (CID hints only) in a temporary
# directory, serves it on 127.0.0.1 with `python3 -m http.server` and drives headless Chromium with
# `playwright cli`. Saves into <out-dir>: screenshot.png and result.json (window.P10_RESULT), then
# corrupt.json and corrupt.png for ?corrupt=<cid> (default: the e2 le_trans3 judgment; override
# with CORRUPT_CID). Exits non-zero unless, independently: the page verifies; its discovery had no
# typed failure; the pinned malicious upgrade's refusal is demonstrated (recorded and current
# rejected, candidate accepted, refused, not authorized by a signed decision); the installed
# epoch-2 transition is backed by a signed decision wiki_web.wasm verified (accepted, generation
# 0, its successor policy is the v2-epoch2 root's pinned policy); and the negative run does not
# verify.
set -eu
store=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
web=$(cd "$(dirname "$0")" && pwd)
session=p10-web-$$
wasm=$("$web/build-wasm.sh")

# The served site and the browser's working files (playwright cli writes .playwright-cli/ into
# its working directory) live in one temporary directory.
work=$(mktemp -d)
stage=$work/site
mkdir "$stage"
cd "$work"
server=
cleanup() {
  playwright cli -s="$session" close >/dev/null 2>&1 || true
  [ -z "$server" ] || kill "$server" 2>/dev/null || true
  rm -rf "$work"
}
trap cleanup EXIT INT TERM
cp "$web/www/index.html" "$web/www/app.js" "$wasm" "$stage/"
cp -R "$store/blocks" "$stage/blocks"
[ ! -f "$store/evidence.json" ] || cp "$store/evidence.json" "$stage/"

port=$(python3 -I -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
python3 -I -m http.server "$port" --bind 127.0.0.1 --directory "$stage" >"$work/server.log" 2>&1 &
server=$!
url=http://127.0.0.1:$port/index.html
curl -sf --retry 20 --retry-connrefused --retry-delay 1 -o /dev/null "$url"

corrupt=${CORRUPT_CID:-$(python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["judgments"]["e2 le_trans3"])' "$store/evidence.json")}

# The page resolves window.P10_DONE with window.P10_RESULT once every re-execution is compared.
capture() { # capture <url> <json> <png>
  playwright cli -s="$session" goto "$1" >/dev/null
  playwright cli -s="$session" eval 'async () => JSON.stringify(await window.P10_DONE)' --filename="$2.raw" >/dev/null
  python3 -I -c '
import json, sys
raw = open(sys.argv[1]).read().strip()
value = json.loads(raw)
value = json.loads(value) if isinstance(value, str) else value
json.dump(value, open(sys.argv[2], "w"), indent=1)
s = value.get("summary") or {}
print(sys.argv[2], value["status"], "blocks %s/%s" % (s.get("blocksVerified"), s.get("blocksSupplied")),
      "re-executions %s/%s" % (s.get("reexecutionsAgreeing"), s.get("reexecutions")),
      "failures %s" % s.get("failures"))
' "$2.raw" "$2"
  rm -f "$2.raw"
  playwright cli -s="$session" screenshot --full-page --filename="$3" >/dev/null
}

playwright cli -s="$session" open about:blank >/dev/null
playwright cli -s="$session" resize 1360 900 >/dev/null
capture "$url" "$out/result.json" "$out/screenshot.png"
capture "$url?corrupt=$corrupt" "$out/corrupt.json" "$out/corrupt.png"

python3 -I -c '
import json, sys
result = json.load(open(sys.argv[1]))
s = result.get("summary") or {}
ok = result["status"] == "verified" and s.get("verified") is True
discovery = s.get("fetchFailures") == 0 and not (result.get("fetch") or {}).get("failures")
upgrade = s.get("upgrade") or {}
cases = upgrade.get("cases") or []
shown = [c for c in cases if c.get("recorded") == "rejected" and c.get("current") == "rejected"
         and c.get("candidate") == "accepted" and c.get("refused") is True and c.get("inCorpus") is True]
refusal = (upgrade.get("status") == "demonstrated" and len(shown) > 0 and all(c.get("complete") for c in cases)
           and not any(c.get("authorizedBySignedDecision") for c in cases))
transition = s.get("transition") or {}
backed = [t for t in transition.get("decisions") or [] if t.get("authorized") is True and t.get("outcome") == "accepted"
          and t.get("generation") == 0 and "v2-epoch2" in (t.get("successorRoots") or [])]
installed = transition.get("status") == "authorized" and len(backed) > 0
negative = json.load(open(sys.argv[2]))["status"] == "failed"
print("browser verified:", ok, "| discovery clean:", discovery, "| upgrade refusal demonstrated:", refusal,
      "(%d/%d cases)" % (len(shown), len(cases)), "| epoch-2 transition signed:", installed,
      "| corrupt run refused:", negative)
sys.exit(0 if ok and discovery and refusal and installed and negative else 1)
' "$out/result.json" "$out/corrupt.json"
