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
# Check library ownership by module name across source directories, as the Lake cache does.
python3 -I - <<'PY' || status=1
import pathlib, sys, tomllib
from collections import defaultdict

names = {"Silmaril", "SilmarilSpecTec", "SilmarilSpecTecMeta", "SilmarilWasiWit",
         "SilmarilWasmProject", "SilmarilLogicGraphData", "SilmarilMilawa"}
libraries = tomllib.load(open("lakefile.toml", "rb"))["lean_lib"]
source_roots = {}
glob_owners = defaultdict(set)
for lib in libraries:
    name = lib["name"]
    source_roots[name] = pathlib.Path(lib.get("srcDir", "."))
    roots = lib.get("roots") or [name]
    for glob in lib.get("globs") or roots:
        glob_owners[glob].add(name)

def owners(module):
    found = glob_owners.get(module, set()) | glob_owners.get(module + ".*", set())
    prefix = module
    while "." in prefix:
        prefix = prefix.rsplit(".", 1)[0]
        found.update(glob_owners.get(prefix + ".*", ()))
        found.update(glob_owners.get(prefix + ".+", ()))
    return found

# A root matched by its library's globs also claims every module below it.
for lib in libraries:
    name = lib["name"]
    for root in lib.get("roots") or [name]:
        if name in owners(root):
            glob_owners[root + ".+"].add(name)

bad = 0
for root in sorted({source_roots[name] for name in names if name in source_roots}):
    paths = sorted((root / "Silmaril").rglob("*.lean"))
    if (root / "Silmaril.lean").is_file():
        paths.append(root / "Silmaril.lean")
    for path in paths:
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        found = owners(module)
        if len(found) != 1 or any(source_roots[name] != root for name in found):
            print(f"error: {path} needs one library owner at {root}; found {sorted(found)}", file=sys.stderr)
            bad = 1
raise SystemExit(bad)
PY
# The generated format-language examples are up to date with the format modules (their names
# are public: lang_<term> definitions and formats.<module>.<term> languages).
python3 -I scripts/languages/format_examples.py --check || status=1
python3 -I scripts/check-function-imports.py || status=1
exit $status
