#!/usr/bin/env bash
# Opt-in differential fixture, not a general Cerberus output parser.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo 'usage: check-upstream-global.sh CERBERUS_CHECKOUT OUTPUT_DIRECTORY' >&2
  exit 2
fi
checkout=$(realpath "$1")
root=$(cd "$(dirname "$0")/../.." && pwd)
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[[ $(git -C "$checkout" rev-parse HEAD) == "$pin" ]]
git -C "$checkout" diff --quiet HEAD --
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
exe="$CERB_INSTALL_PREFIX/bin/cerberus-bmc"
cat_model="$checkout/runtime/bmc/rc11.cat"
source="$root/tests/cerberus/fixtures/global-reader.c"
mkdir -p "$2"
out=$(realpath "$2")/upstream
mkdir "$out"
cd "$out"
"$exe" --version >version 2>version.stderr
grep -Fx 'git-b3e11ea' version
sha256sum "$exe" "$cat_model" "$source" >inputs.sha256
cmd=("$exe" --nolibc --bmc=true --bmc-mode=c --bmc_conc=true --bmc_fn=read_g
  --bmc_max_depth=3 --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6
  --bmc-cat="$cat_model" "$source")
printf '%q ' "${cmd[@]}" >command
printf '\n' >>command
status=0
timeout 45s "${cmd[@]}" >stdout 2>stderr || status=$?
printf '%s\n' "$status" >exit-status
if [[ $status != 0 ]]; then
  echo "Cerberus-BMC failed: exit $status; see $out/stdout and $out/stderr" >&2
  exit "$status"
fi
python3 - <<'PY'
from pathlib import Path
import re


def require(ok, message):
    if not ok:
        raise SystemExit(f'upstream fixture differs: {message}')


log = Path('stdout').read_text()
for line in ('# actions: 3', '# consistent executions: 1', '# executions with races: 0',
             'Return values: (specified_Int 17)', 'No errors found. :)'):
    require(line in log.splitlines(), f'missing {line!r} in stdout')
pre = re.search(r'^>>Initial:\n(.*?)^>>Actions:\n(.*?)^>>PO:\n(.*?)^ASW:', log, re.M | re.S)
require(pre is not None, 'missing debug pre-execution')
action = r'^Action\(,,(\w+)\((\d+),(-?\d+),([A-Za-z]+),'
initial = re.findall(action, pre[1], re.M)
ordinary = re.findall(action, pre[2], re.M)
require(len(initial) == 1 and initial[0][0] == 'Store' and initial[0][2:] == ('-1', 'NA')
        and 'unspecified_Int' in pre[1], 'expected one unspecified initial NA write')
require(len(ordinary) == 2, 'expected two ordinary actions')
writes = [r for r in ordinary if r[0] == 'Store' and r[3] == 'NA']
reads = [r for r in ordinary if r[0] == 'Load' and r[3] == 'NA']
require(len(writes) == len(reads) == 1 and writes[0][2] == reads[0][2] == '0',
        'expected an ordinary NA write and load in the same thread')
init, w, r = initial[0][1], writes[0][1], reads[0][1]
require(len({init, w, r}) == 3, 'action IDs must be distinct')
require(pre[3].strip() == f'({w},{r})', 'raw upstream PO edge differs')
require(sorted(p.name for p in Path('.').glob('graph_*.dot')) == ['graph_0.dot'], 'one DOT execution required')
dot = Path('graph_0.dot').read_text()
nodes = re.findall(r'^\s*n(\d+) \[label="([^"]+)"', dot, re.M)
require(len(nodes) == 2 and {n for n, _ in nodes} == {w, r}, 'visible node set differs')
labels = dict(nodes)
w_value = re.fullmatch(r'[^:]+:Wna (.+)=17', labels[w])
r_value = re.fullmatch(r'[^:]+:Rna (.+)=17', labels[r])
require(w_value and r_value and w_value[1] == r_value[1], 'expected equal-location Wna/Rna of 17')
edges = re.findall(r'^\s*n(\d+) -> n(\d+) \[(.*)\];$', dot, re.M)
for relation in ('sb', 'rf'):
    endpoints = [(a, b) for a, b, attrs in edges if f'>{relation}</font>' in attrs]
    require(endpoints == [(w, r)], f'visible {relation} differs')
print(f'upstream→Lean IDs: initial {init}→20, write {w}→21, read {r}→22; ordinary thread 0→4')
print('matched read=17, visible Wna/Rna, sb=[(21,22)] and rf=[(21,22)]')
PY
sha256sum stdout stderr graph_0.dot >outputs.sha256
