# Common-end splitting with explicit calls

Import `Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Thms`.
`normalize` takes a list of `Calls.Block` and returns an optional list.
`raw_normalize` identifies its raw projection, including rejection, with
[Normalize.normalize](../Normalize/README.md). Each shortened prefix has
a boring jump and no continuation. The retained terminal keeps its own
metadata. Structural acceptance alone does not establish that the original
and retained call sites agree.

## Compositional contract

`splitStep` handles any retained terminal, including indirect calls and
returns. The original is `joined` from the prefix and the terminal, with
the same types, target, kind and continuation. Given valid layout, addresses
and RIP offset, prove `Ready` for the prefix. This says that for every
remaining body and terminal handler the prefix transforms the guest and
memory, synchronizes RIP to the cut, preserves the expected list and
leaves the temporary environment empty. The lemma derives both the new
jump and agreement of the retained step with the entire original step.

Use lookup facts and this lemma to prove `Compatible` per round.
Unchanged lookups, faults and early exits can use the one-step alternative.
The two-step alternative preserves the expected list at the intermediate
point, so a live machine cannot terminate there. `Certified` collects
these obligations. This is a proof interface, without an automatic
checker for call metadata, temporary liveness or re-lifted suffixes.

`simulate` gives a per-round fuel bound from f through 2f.
`result_iff` preserves and reflects reachability of each exact result
other than fuel exhaustion. Successful results include the guest, expected
list, memory bytes and ordered events. The reverse implication uses
persistence under additional fuel. Empty expected lists terminate even
at zero fuel. No equality of intermediate traces or fixed fuel is claimed.

## Example

[Checks](../../../../../Proofs/Machine/Ghidra/Varint/VexGhidra/NormalizeCalls/Checks.lean)
certifies the split of an outer direct call at 0 with retained call at 1,
for every starting machine at the example layout. The prefix writes RAX
and RIP. The retained call pushes 2 and the nested call pushes 11.
The expected list reaches [11, 2, 99]. Returns load the saved addresses
from memory and the external return empties the list. With synthetic
fixed stack slots, stores at 24 and 16 precede loads at 16 and 24.
The full final machines agree at five original and six normalized steps.
The normalized program exhausts at five. These synthetic IRSBs are
interpreter examples, without a machine-byte or ABI validation claim.

## Replay

Run from the root with the pinned Lean toolchain. The only Calls dependency
is [Calls.Defs](https://github.com/hiloopai/silmaril-lean/blob/e3dedf8e7e47d51b39318451896f1b4cd77e9f0a/Silmaril/Machine/Ghidra/Varint/VexGhidra/Calls/Defs.lean).
For a checkout without Calls, use the pinned source in the temporary
build directory. The checks print axiom dependencies.

```sh
set -eu
d=Silmaril/Machine/Ghidra/Varint
v=$d/VexGhidra
p=Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/NormalizeCalls
work=$(mktemp -d)
cp lean-toolchain "$work"
files="$d/Codec/Memory $d/Codec/PCode $v/Vex $v/Normalize/Defs $v/Calls/Defs
$v/NormalizeCalls/Defs $p/Core $v/NormalizeCalls/Thms $p/Checks"
for f in $files; do
  mkdir -p "$work/$(dirname "$f")"
  if [ "$f" = "$v/Calls/Defs" ] && [ ! -f "$f.lean" ]; then
    rev=e3dedf8e7e47d51b39318451896f1b4cd77e9f0a
    git cat-file -e "$rev" 2>/dev/null || git fetch origin "$rev"
    git show "$rev:$f.lean" > "$work/$f.lean"
  else
    cp "$f.lean" "$work/$f.lean"
  fi
done
cd "$work"
export LEAN_PATH="$work"
for f in $files; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
leanchecker --fresh Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Checks
```
