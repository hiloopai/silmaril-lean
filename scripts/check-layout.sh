#!/usr/bin/env bash
# Cheap textual layout checks until `sil` takes them over (docs/design.md):
# no `axiom` declarations, no `native_decide`, and no module importing another
# topic's Proofs/Raw tree from outside it.
set -euo pipefail
cd "$(dirname "$0")/.."
status=0
if [[ ! -f Silmaril.lean || ! -r Silmaril.lean ]]; then
  echo "error: missing or unreadable Silmaril.lean" >&2
  status=1
fi
# Both grep rules require a literal substring. Walk the tree once, then
# apply the original locale-sensitive expressions only to possible matches.
{ LC_ALL=C grep -rlaFZ --include='*.lean' -e 'axiom ' -e native_decide Silmaril || [ "$?" -eq 1 ]; } |
  xargs -0 -r bash -c '
    status=0
    if grep -nHE "^\s*(private |protected )?axiom " -- "$@"; then
      echo "error: axiom declarations are not allowed (policy.toml)" >&2; status=1
    elif [ "$?" -ne 1 ]; then status=1
    fi
    if grep -nHw native_decide -- "$@"; then
      echo "error: native_decide is not allowed" >&2; status=1
    elif [ "$?" -ne 1 ]; then status=1
    fi
    exit "$status"
  ' _ || status=1
# Proofs/Raw of topic Silmaril.{Proofs,Raw}.<Region>.<Topic> may be imported only
# from the same region and topic, in the header, Proofs or Raw trees. One awk
# pass over every module: a per-file shell loop took 15 s on CI.
find Silmaril -name '*.lean' -print0 | xargs -0 -r awk '
  function topic(name,   parts, n) {
    sub(/^Silmaril\.(Proofs\.|Raw\.)?/, "", name)
    n = split(name, parts, ".")
    return n > 1 ? parts[1] "." parts[2] : parts[1]
  }
  FNR == 1 { mod = FILENAME; sub(/\.lean$/, "", mod); gsub("/", ".", mod); own = topic(mod) }
  /^(public )?(meta )?import (all )?Silmaril\.(Proofs|Raw)\.[A-Za-z0-9_.]+/ {
    match($0, /Silmaril\.(Proofs|Raw)\.[A-Za-z0-9_.]+/)
    dep = substr($0, RSTART, RLENGTH)
    if (topic(dep) != own) {
      print FILENAME ": imports " dep " from another topic; import its Thms header instead" > "/dev/stderr"
      bad = 1
    }
  }
  END { if (bad) exit 1 }' || status=1
# Each Silmaril module is matched by the globs of exactly one of `Silmaril`, `SilmarilSpecTec`
# `SilmarilSpecTecMeta`, `SilmarilWasiWit`, `SilmarilWasmProject` and `SilmarilLogicGraphData`
# (lakefile.toml lists `Silmaril`'s globs because Lake globs cannot exclude).
python3 -I - <<'PY' || status=1
import pathlib, re, tomllib
libraries = tomllib.load(open("lakefile.toml", "rb"))["lean_lib"]

def compile_globs(globs):
    # A.* covers A and its descendants. A.+ covers only descendants.
    exact = set()
    prefixes = []
    for g in globs:
        if g.endswith((".*", ".+")):
            prefixes.append(g[:-1])
        if not g.endswith(".+"):
            exact.add(g.removesuffix(".*"))
    return exact, tuple(prefixes)

libs = {l["name"]: compile_globs(l["globs"]) for l in libraries
        if l["name"] in ("Silmaril", "SilmarilSpecTec", "SilmarilSpecTecMeta", "SilmarilWasiWit", "SilmarilWasmProject", "SilmarilLogicGraphData")}
bad = 0
for p in sorted(pathlib.Path("Silmaril").rglob("*.lean")) + [pathlib.Path("Silmaril.lean")]:
    m = ".".join(p.with_suffix("").parts)
    owners = [n for n, (exact, prefixes) in libs.items() if m in exact or m.startswith(prefixes)]
    if len(owners) != 1:
        print(f"error: {p} is matched by {owners or 'no'} library globs in lakefile.toml", file=__import__("sys").stderr)
        bad = 1
# These Wasm tests can reuse strict builds only while they are proof-only.
graph, = (lib for lib in libraries if lib["name"] == "WasmIndirectGraphEntryTests")
directory = pathlib.Path(graph["srcDir"])
fixtures = [directory / (root + ".lean") for root in graph["roots"]]
if set(directory.rglob("*.lean")) != set(fixtures):
    raise SystemExit(f"error: {directory} fixtures differ from the Lake roots")
effects = re.compile(r"#\w+|\b(?:IO|unsafe|(?:builtin_)?initialize|run_cmd|run_tac|run_elab|"
                     r"(?:elab|macro)(?:_rules)?|include_str|include_bytes|dbg_trace|logInfo|"
                     r"set_option|axiom|native_decide)\b")
for p in fixtures:
    if match := effects.search(p.read_text()):
        raise SystemExit(f"error: {p} uses {match[0]} in a proof-only Lake fixture")
raise SystemExit(bad)
PY
# The generated format-language examples are up to date with the format modules (their names
# are public: lang_<term> definitions and formats.<module>.<term> languages).
python3 -I scripts/languages/format_examples.py --check || status=1
python3 -I scripts/check-function-imports.py || status=1
# Lake does not track files read by `blake3_pages_def`; recompute every pinned digest so a changed
# file fails even when the module that pins it is restored from the cache.
python3 -I tests/crypto/blake3-paged/reference.py pins || status=1
exit $status
