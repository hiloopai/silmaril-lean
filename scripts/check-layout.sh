#!/usr/bin/env bash
# Cheap textual layout checks until `sil` takes them over (docs/design.md):
# no `axiom` declarations, no `native_decide`, and no module importing another
# topic's Proofs/Raw tree from outside it.
set -euo pipefail
cd "$(dirname "$0")/.."
source_dirs=(Silmaril opt-in/milawa/Silmaril)
status=0
if grep -rnE '^\s*(private |protected )?axiom ' "${source_dirs[@]}" --include='*.lean'; then
  echo "error: axiom declarations are not allowed (policy.toml)" >&2; status=1
fi
if grep -rnw 'native_decide' "${source_dirs[@]}" --include='*.lean'; then
  echo "error: native_decide is not allowed" >&2; status=1
fi
# Proofs/Raw of topic Silmaril.{Proofs,Raw}.<Region>.<Topic> may be imported only
# from the same region and topic, in the header, Proofs or Raw trees. One awk
# pass over every module: a per-file shell loop took 15 s on CI.
find "${source_dirs[@]}" -name '*.lean' -print0 | xargs -0 awk '
  function topic(name,   parts, n) {
    sub(/^Silmaril\.(Proofs\.|Raw\.)?/, "", name)
    n = split(name, parts, ".")
    return n > 1 ? parts[1] "." parts[2] : parts[1]
  }
  FNR == 1 { mod = FILENAME; sub(/^opt-in\/milawa\//, "", mod); sub(/\.lean$/, "", mod); gsub("/", ".", mod); own = topic(mod) }
  /^(public )?(meta )?import (all )?Silmaril\.(Proofs|Raw)\.[A-Za-z0-9_.]+/ {
    match($0, /Silmaril\.(Proofs|Raw)\.[A-Za-z0-9_.]+/)
    dep = substr($0, RSTART, RLENGTH)
    if (topic(dep) != own) {
      print FILENAME ": imports " dep " from another topic; import its Thms header instead" > "/dev/stderr"
      bad = 1
    }
  }
  END { exit bad }' || status=1
# Each module in these source trees is matched by exactly one library's globs.
python3 -I - <<'PY' || status=1
import pathlib, tomllib
names = {"Silmaril", "SilmarilSpecTec", "SilmarilSpecTecMeta", "SilmarilWasiWit",
         "SilmarilWasmProject", "SilmarilLogicGraphData", "SilmarilMilawa"}
libs = [lib for lib in tomllib.load(open("lakefile.toml", "rb"))["lean_lib"] if lib["name"] in names]
roots = {pathlib.Path(lib.get("srcDir", ".")) for lib in libs}
def hit(g, m):
    if g.endswith(".*"): return m == g[:-2] or m.startswith(g[:-1])
    if g.endswith(".+"): return m.startswith(g[:-1])
    return m == g
bad = 0
for root in sorted(roots):
    paths = sorted((root / "Silmaril").rglob("*.lean"))
    if (root / "Silmaril.lean").is_file():
        paths.append(root / "Silmaril.lean")
    for p in paths:
        m = ".".join(p.relative_to(root).with_suffix("").parts)
        owners = [lib["name"] for lib in libs
                  if pathlib.Path(lib.get("srcDir", ".")) == root
                  and any(hit(g, m) for g in lib["globs"])]
        if len(owners) != 1:
            print(f"error: {p} is matched by {owners or 'no'} library globs in lakefile.toml",
                  file=__import__("sys").stderr)
            bad = 1
raise SystemExit(bad)
PY
# The generated format-language examples are up to date with the format modules (their names
# are public: lang_<term> definitions and formats.<module>.<term> languages).
python3 -I scripts/languages/format_examples.py --check || status=1
python3 -I scripts/check-function-imports.py || status=1
exit $status
