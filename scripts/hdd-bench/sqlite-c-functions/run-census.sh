#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "usage: $0 OUTPUT_DIRECTORY" >&2
  exit 2
fi

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd -P)
out=$(mkdir -p -- "$1" && cd -- "$1" && pwd -P)
image=silmaril/sqlite-c-functions-clang19:1

docker build --network host -t "$image" -f "$repo/scripts/hdd-bench/sqlite-c-functions/Dockerfile" "$repo/scripts/hdd-bench/sqlite-c-functions"
docker run --rm -i --network host \
  --mount "type=bind,src=$repo,dst=/repo,readonly" \
  --mount "type=bind,src=$out,dst=/out" \
  "$image" python3 /repo/scripts/hdd-bench/sqlite-c-functions/census.py \
    --source /repo/corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c \
    --out /out/census.json
