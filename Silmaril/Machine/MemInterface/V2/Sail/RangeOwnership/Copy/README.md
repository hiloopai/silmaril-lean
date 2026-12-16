# Concurrent byte copy in Neel Krishnaswami’s standard SSA

Neel Krishnaswami authored *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[notice](../../../../../../../NOTICES/KrishnaswamiSSA/README.md).
The copy program, proofs and examples here are new Silmaril work.
They use the pinned calculus and scheduler unchanged.

## Contract

[The program](Defs.lean) forks a child with two exclusive ranges of
length `n`. At each offset the child loads a source byte and stores
**the bound read reply** at the destination. The parent keeps one
other byte, writes it and joins. No thread takes a lock.

[The public theorems](Thms.lean) prove race freedom on the raw Sail
scheduler and specify the entire memory at every completed run.
Write `m` for the initial byte map and `j` for the job.

| Address | Final observation `updated j n m` |
| --- | --- |
| `j.dst + k` for `k < n` | `m (j.src + k)` |
| `j.peer` | `some j.put` |
| Everywhere else | `m` unchanged, including the source, outside frame and unmapped addresses |

`readback` gives a list of exactly `n` bytes read in ascending order
from the original source, the final source and the final destination.
The code visits offsets in **descending** order. It is a family of
statically unrolled SSA regions indexed by any natural length. It
uses one variable per addressed location and two result binders per
iteration. The byte view `j.before` occurs in logical annotations
and the witness word. It never supplies the child's store operand.

## Assumptions and proof index

`Input` requires location terms to resolve at the chosen environment,
a three-way heap split and [an admissible start](../../../../../../SSA/SeparationInstitution/ReleaseAcquire/Defs.lean).
Input names must be reserved, the source memory well formed, and the
owned heap visible to the root. The remaining frame can be nonempty.
The Sail map must encode the entire initial heap exactly as numeric
bytes. Only the owned cells use `j.before`. The split **implies**
non-overlap. The input carries no schedule, permissions or race premise.

| Pinned source under `lean/SSA/` | New result |
| --- | --- |
| `Std/Specs.lean`, `Std/Fml.lean`, `Conc/Rules.lean` | `loop_der` frames a suffix already copied and an arbitrary assertion. `derived` types the concurrent region in both modes using `CDerOn` with `NoEqEffect`. The join restores the two ranges. |
| `Std/Thr.lean`, `Conc/Valid.lean` | `pre_iff`, `post_iff`, `separated` and `input_byte` connect logical points-to assertions to the actual bytes. `total` gives RA source safety, no divergence or reachable blocking, and completion from every reachable prefix. |
| `Thread/PoolClosed4.lean`, also `notes/concurrent/proofs-safety.md` K2 | `static` and the certified pool from `total` feed [RangeOwnership](../README.md). `drf` excludes even a first racing offer with a tentative reply, under both policies on SC, synchronized RA and mixed TSO. |
| `Thread/World.lean`, `Nom/Restriction.lean` | The source postcondition permits a subheap and renaming of private names. `domain` excludes allocation and free at every cut. The bound names miss every initially live address, and numeric values are fixed by renaming. `ra_result` and `standard_result` recover the literal byte map at **all** source exits. |
| `Thread/Pool.lean`, also `notes/concurrent/model.md` §5.5 | `raw_result` takes any feasible raw word ending in a done pool. It infers permissions, replays the same word to both source exits and proves the exact observation. `runs` constructs such a word for **every positive length** with representable addresses and a fresh child ID. |

The [range formulas](../Bytes/Thms.lean) use the intervals of
[RangeCSL](../../../../../../SSA/RangeCSL/README.md).
Under resolution and full ownership, `Bytes.whole` identifies their
numeric payloads with the full-share slice. The standard heap does
not support sharing the source with a second reader.

### Scope of the scheduler comparison

- For `runs`, `Fits` requires both exclusive ends to be at most `2^64`
  and the peer address to be below `2^64`. The fresh child ID is a
  scheduler name. `packed` and `fresh` supply all other premises
  for the contiguous layout at arbitrary length and byte contents.
- Source totality does not assert fairness or termination of a Sail
  scheduler. The raw result uses the owner's overlay at undrained
  TSO cuts. The witnessed TSO run ends with empty buffers.
- This is a byte-wise copy between separate live ranges. The proofs
  cover neither overlapping moves nor an atomic bulk instruction,
  runtime pointer arithmetic, allocation or object lifetime.

## Reproduce a three-byte interleaving

The child loads address 2, the parent writes 233 at address 6, and
the child stores its saved reply at address 5. Two more load/store
pairs, finish and join complete the word. The last example allows
**any** feasible word reaching a done pool.

Save the following as `Client.lean`.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open RangeOwnership InfiniteScheduler RaceUB
open Silmaril.X86.MemoryModel.Tso
open Copy.Packed

noncomputable section

def view (a : Nat) : Byte := BitVec.ofNat 8 (7 + a)
def j := job 3 view 233
def m := bytes 3 view
def x := Copy.initial (vars 6) j 3 (env 6) (start 3 view)

example (p : Policy) (b : RaceLadder.Model) :
    ¬ Fault (Protocol.schedule (raw 0)) id p (RangeOwnership.step b) x (origin b m) :=
  Copy.drf (Copy.packed 3 view 233) p b

example : ∃ y o r, y.1.pool.Done .unit ∧ y.2.status 7 = .joined ∧
    Visible.Runs (Protocol.schedule (raw 0)) x (Copy.word j 0 7 2) y ∧
    ∀ b p, MixedScheduler.Checked b p 0 (label x o) (label y r)
      m (Copy.word j 0 7 2) (Copy.updated j 3 m) := by
  obtain ⟨y, o, r, _, _, _, done, joined, sched, checked, _⟩ :=
    Copy.runs (k := 2) (Copy.packed 3 view 233) (by unfold Copy.Fits job; decide)
      (Copy.fresh 3 view 233)
  exact ⟨y, o, r, done, joined, sched, checked⟩

example {y : RawState PUnit} {es : List (Action Nat)} {b : RaceLadder.Model} {v : Store b}
    (sched : Visible.Runs (Protocol.schedule (raw 0)) x es y)
    (mem : Execution (RangeOwnership.step b) (origin b m) es v)
    (done : y.1.pool.Done .unit) :
    ∃ r, readMem (observe b r v) 0 7 = some [7, 8, 9, 7, 8, 9, 233] ∧
      observe b r v 7 = none := by
  obtain ⟨r, _, _, eq, _⟩ := Copy.raw_result (Copy.packed 3 view 233) sched mem done
  refine ⟨r, ?_⟩
  rw [eq]
  decide

#print axioms Copy.drf
#print axioms Copy.raw_result
#print axioms Copy.runs
```

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Thms
```
