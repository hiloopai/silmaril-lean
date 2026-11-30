#!/usr/bin/env bash
# Regenerate the admitted normalized boundary using the pinned logical identity export.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
mode=${1:---check}
[[ $# -le 1 && ( $mode == --check || $mode == --write ) ]] || {
  echo "usage: $0 [--check|--write]" >&2
  exit 2
}

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
receipt=tools/sqlite-lemon/pins.json
base=$(jq -r '.sourceBase + "/" + .revision' "$receipt")
for path in tool/lemon.c tool/lempar.c src/parse.y; do
  curl -fsSL --retry 3 "$base/$path" -o "$scratch/${path##*/}"
  printf '%s  %s\n' "$(jq -r --arg path "$path" '.sha256[$path]' "$receipt")" \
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

lake build --wfail +Silmaril.Formats.Lemon.Table.Construction.Defs \
  +Silmaril.Formats.Lemon.Semantics.Execution.Normalize.Defs \
  +Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs \
  +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Native
for profile in Default Extended; do
  lake env lean --run tools/sqlite-lemon/normalized-input.lean "${profile,,}" \
    "$scratch/$profile.logical" "$scratch/$profile.lean"
  target="Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/$profile.lean"
  if [[ $mode == --write ]]; then
    cp "$scratch/$profile.lean" "$target"
  else
    cmp "$scratch/$profile.lean" "$target"
  fi
done
