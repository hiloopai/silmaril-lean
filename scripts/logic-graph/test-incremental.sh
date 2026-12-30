#!/usr/bin/env bash
# Regression test for the logic graph's records files (docs/projects/logic-graph.md): editing a
# file under silmaril/logic-graph/ must rebuild its loader incrementally (the `SilmarilLogicGraphData`
# library `needs` the `logicGraphRecords` input), and the edited records must be what the loaded
# environment exports. It adds a probe record to pending.toml, checks that Lake rebuilds
# the loader so that `#silmaril logic_pending` lists the probe, then restores
# the file and checks that the probe is gone again (the loader may then come from the cache). The working tree is restored on exit.
set -euo pipefail
cd "$(dirname "$0")/../.."
LAKE=${LAKE:-lake}

# The three builds traverse a mostly warm dependency graph. On wide hosts
# limit Lake worker contention and avoid another pool of stat workers for
# each Git diff, as in the parallel checks. Respect caller-supplied settings.
if cpus=$(nproc 2>/dev/null) && [[ $cpus =~ ^[1-9][0-9]*$ ]] && (( cpus > 4 )); then
  export LEAN_NUM_THREADS=${LEAN_NUM_THREADS-4}
  if [[ -z ${GIT_CONFIG_COUNT+x} && -z ${GIT_CONFIG_PARAMETERS+x} &&
        -z ${!GIT_CONFIG_KEY_*} && -z ${!GIT_CONFIG_VALUE_*} ]]; then
    export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.preloadIndex GIT_CONFIG_VALUE_0=false
  fi
fi

# Hold the workspace lock through restoration, including the EXIT trap. The
# Python child locks the open file description kept by this shell on fd 9.
mkdir -p .lake
exec 9>>.lake/logic-graph-check.lock
python3 -I -c 'import fcntl; fcntl.flock(9, fcntl.LOCK_EX)'

file=silmaril/logic-graph/pending.toml
work=$(mktemp -d)
backup=$work/pending.toml
probe=$work/List.lean
restore_needed=false
trap 'if [[ $restore_needed == true ]]; then cp "$backup" "$file"; fi; rm -rf "$work"' EXIT
cp "$file" "$backup"
printf 'import Silmaril.LogicGraph.Hets.Defs\n#silmaril logic_pending\n' > "$probe"
listed() {
  local listing
  if ! listing=$(SILMARIL_FIXTURE_ENV="$work/lake.json" python3 -IS tools/fixture-env.py lean "$probe" 2>&1); then
    printf '%s\n' "$listing" >&2
    return 1
  fi
  grep -Fc 'pending.incremental-probe' <<< "$listing" || test "$?" = 1
}

$LAKE build --wfail SilmarilLogicGraphData > /dev/null
# Only the records and compiled loader change. Resolve the workspace once,
# but read the current oleans in a fresh Lean process after each strict build.
python3 -IS tools/fixture-env.py --snapshot "$LAKE" "$work/lake.json"
count=$(listed)
[ "$count" = 0 ] || { echo "test-incremental: the probe is already loaded" >&2; exit 1; }

# a title unique to this run, so that no artifact cache holds the edited loader
restore_needed=true
printf '\n[[logic_pending]]\nname = "pending.incremental-probe"\ntitle = "Incremental probe %s"\nnodes = 1\nedges = 0\nstatus = "pending-port"\n' "$(date +%s%N)-$$" >> "$file"
$LAKE build --wfail SilmarilLogicGraphData > /dev/null
count=$(listed)
[ "$count" = 1 ] || { echo "test-incremental: editing $file did not rebuild its loader (the edited record is not loaded)" >&2; exit 1; }

# Restoring the file brings back content Lake may already hold in its artifact cache (CI), so the
# loader may be restored rather than rebuilt: what must hold is that the probe is gone again.
cp "$backup" "$file"
restore_needed=false
$LAKE build --wfail SilmarilLogicGraphData > /dev/null
count=$(listed)
[ "$count" = 0 ] || { echo "test-incremental: restoring $file left the removed record loaded" >&2; exit 1; }
echo "test-incremental: ok"
