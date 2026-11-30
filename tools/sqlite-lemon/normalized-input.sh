#!/usr/bin/env bash
# Regenerate the normalized boundary or its state-order witnesses.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
mode=${1:---check}
[[ $# -le 1 && ( $mode == --check || $mode == --write ||
  $mode == --check-order || $mode == --write-order ) ]] || {
  echo "usage: $0 [--check|--write|--check-order|--write-order]" >&2
  exit 2
}

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
receipt=tools/sqlite-lemon/pins.json
lake=${LAKE:-lake}
python=${PYTHON:-python3}
sources=(tool/lemon.c tool/lempar.c src/parse.y)
pins=$("$python" - "$receipt" "${sources[@]}" <<'PYJSON'
import json
import sys

with open(sys.argv[1]) as receipt:
    data = json.load(receipt)
print(data["sourceBase"] + "/" + data["revision"], *(data["sha256"][path] for path in sys.argv[2:]))
PYJSON
)
read -r base lemon_hash template_hash grammar_hash <<< "$pins"
digests=("$lemon_hash" "$template_hash" "$grammar_hash")
for i in "${!sources[@]}"; do
  path=${sources[i]}
  curl -fsSL --retry 3 "$base/$path" -o "$scratch/${path##*/}"
  printf '%s  %s\n' "${digests[i]}" \
    "$scratch/${path##*/}" | sha256sum --check
done

awk '
  /^PRIVATE void buildshifts\(struct lemon \*, struct state \*\);/ {
    print "#include \"logical-export.inc\""; helper++
  }
  { print }
  /^    newstp = getstate\(lemp\);$/ { print "    logical_edge(stp, sp, newstp);"; edge++ }
  /^    FindActions\(&lem\);$/ { print "    logical_dump(&lem);"; logical++ }
  /^    ResortStates\(&lem\);$/ { print "    packed_identities(&lem);"; identity++ }
  END { if (helper != 1 || edge != 1 || logical != 1 || identity != 1) exit 1 }
' "$scratch/lemon.c" > "$scratch/export.c"
cc -O2 -I "$root/tools/sqlite-lemon" "$scratch/export.c" -o "$scratch/export"

(
  cd "$scratch"
  ./export -l -q parse.y > Default.logical
  ./export -l -q -DSQLITE_ENABLE_UPDATE_DELETE_LIMIT -DSQLITE_ENABLE_ORDERED_SET_AGGREGATES \
    parse.y > Extended.logical
)

if [[ $mode == *-order ]]; then
  "$lake" build --wfail +Silmaril.Formats.Lemon.Table.Construction.Defs \
    +Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Defs \
    +Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Defs \
    +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Defs \
    +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default \
    +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended \
    +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default \
    +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
  for profile in Default Extended; do
    generated="$scratch/$profile"
    mkdir -p "$generated"
    "$lake" env lean -DwarningAsError=true --run tools/sqlite-lemon/normalization-order.lean \
      "${profile,,}" "$scratch/$profile.logical" "$scratch/$profile.lean" "$generated"
    logical="Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/Logical"
    proofs="Silmaril/Proofs/Formats/Sqlite/Grammar/Lemon/Normalized/Logical/$profile"
    if [[ $mode == --write-order ]]; then
      cp "$scratch/$profile.lean" "$logical/$profile.lean"
      cp "$generated/DiscoveryData.lean" "$logical/$profile/DiscoveryData.lean"
      cp "$generated"/Discovery{,[0-9]*}.lean "$proofs"
    else
      cmp "$scratch/$profile.lean" "$logical/$profile.lean"
      cmp "$generated/DiscoveryData.lean" "$logical/$profile/DiscoveryData.lean"
      for file in "$generated"/Discovery{,[0-9]*}.lean; do
        cmp "$file" "$proofs/${file##*/}"
      done
    fi
  done
  exit
fi

"$lake" build --wfail +Silmaril.Formats.Lemon.Table.Construction.Defs \
  +Silmaril.Formats.Lemon.Semantics.Execution.Normalize.Defs \
  +Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs \
  +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Native
for profile in Default Extended; do
  "$lake" env lean --run tools/sqlite-lemon/normalized-input.lean "${profile,,}" \
    "$scratch/$profile.logical" "$scratch/$profile.lean"
  target="Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/$profile.lean"
  if [[ $mode == --write ]]; then
    cp "$scratch/$profile.lean" "$target"
  else
    cmp "$scratch/$profile.lean" "$target"
  fi
done
