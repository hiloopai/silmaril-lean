# When can two SSA steps be merged?

**Neel Krishnaswami** gives the room criterion and the two-thread heap
example in *ssa-v2*, `notes/lab-assertions-par.md` §§7.5–7.6, lines
558–626, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [public notice](../../../NOTICES/KrishnaswamiSSA/README.md) for
permission, the Lean tree hash and third-party attribution.

Krishnaswami proved the list rules in
[Par/Merge](../../../Silmaril/SSA/Krishnaswami/Par/Merge/Thms.lean).
Here we prove sharp bounds and connect those lists to his
[along-frame machine](../../../Silmaril/SSA/Krishnaswami/Par/Along/Thms.lean)
and two-thread pools. The extensions and examples below are Silmaril
proofs in `SSA.MergeRuns`. The pinned modules are unchanged.

## What the room test decides

`room h` consists of frames that can be joined with the owned part `h`.
`Cov` says that two nonempty lists can be interleaved from first entries
to last, advancing one list at a time and keeping each pair compatible.
Let `L, M, R` be the rooms of three successive parts.

| Edit | Necessary and sufficient for all finite frame lists on this triple |
| --- | --- |
| Drop the middle part | `M ⊆ L ∨ M ⊆ R` |
| Insert it | `L ∩ R ⊆ M` |

[The finite API](../../../Silmaril/SSA/MergeRuns/Thms.lean) gives
`drop_iff` and `insert_iff`. For deletion, one neighbor must
accommodate the **whole** wait. Otherwise use the frame list
`[emp, a, b, emp]`, with `a ∈ M ∖ L` and `b ∈ M ∖ R`, in that
order. For insertion both steps can use the frame of the shortcut.
A singleton list witnesses necessity. This sharpens the second line of
§7.5, where either `L ⊆ M` or `R ⊆ M` suffices. The converses quantify
over unrestricted lists. A particular peer may never visit the witnesses.

## From lists to executions

The [definitions](../../../Silmaril/SSA/MergeRuns/Defs.lean) record the
information needed to schedule a particular path.

* `Trace` records an actual `Machine.ARuns` derivation, with lists of
  owned parts and environment states and a list of move labels. A label
  contains the names made and the mark bit. Initial fit is required even
  on an empty run. `Trace.runs` and `trace_of_runs` erase and recover
  these witnesses.
* `Path` supplies executable thread edges. A `Mobile` edge works in
  every frame compatible with both parts and fresh for its private names.
  `Mobile.alone`, `.of_inv` and `.of_action` connect it to machine steps.
  `Walk` supplies the exact environment transitions. Each list of
  transitions already requires pairwise disjoint private name sets.
* `replay` takes these paths, `Cov E.Fits`, and the freshness tests
  `B # (D ∪ N)`, `N # D` for the total names of the thread `B`,
  environment `N` and initial known set `D`. Here `#` means disjoint.
  It uses I8 (`NoInvent`), W1 (supports of joined parts combine by
  union) and [`AKnown`](../../../Silmaril/SSA/Krishnaswami/Par/AlongNom/Defs.lean)
  for the named environment, its state, the thread and its part.
* `trace_iff` gives the converse under a persistent invariant.
  `Trace.path_of` and `runs_iff` only require mobility and invariant
  closure on successful steps preserving the frame. A faulting residual
  is allowed.

`Trace.drop` and `.insert` work inside arbitrary part lists.
`monotone_cov` and `trace_monotone_iff` collapse finite stretches of
growing or shrinking room. The replacement must supply a mobile path
with the **same residual tree, final part and total private names**.
The walk and labels stay fixed. `Trace.show` and `FaultAt.of_runs`
attach suffix observations. The list rule alone cannot supply a
missing machine edge or compare runs that never reach the residual.

## Finite observations and infinite runs

The [observation criteria](../../../Silmaril/SSA/MergeRuns/Observations/Thms.lean)
characterize the four cases of Krishnaswami's `AShow` and, separately,
a reachable fault. No safety or mobility assumption is needed on a trace.

| Observation | Exact witness |
| --- | --- |
| `exits_iff` | Trace ending at the given return, part and environment state, with both name sets |
| `covers_iff` | Trace reaching the environment state, with any residual |
| `faultAt_iff` | Trace reaching a node whose operation is undefined in the joined world |
| `divAt_iff`, `div_iff` | Finite trace, then bottom or successive nonempty segments of thread steps in the fixed frame, possibly reaching bottom |
| `infs_iff` | A set containing the initial configuration, from each member of which a finite trace with at least one marked move reaches another member |

In the last two criteria the next segment starts with the preceding
residual and enlarged name set. The marked move can occur anywhere
in its segment. This allows rescheduling inside segments while preserving
progress. A defined operation with an empty set of outcomes is blocked.
A wait consisting only of unmarked environment moves does not witness
`AInfs`.

`countdown_finite` and `countdown_not_infs` show why separate finite
witnesses are insufficient. On the first move the environment chooses
a finite budget. For **any** frame stream it admits every finite prefix
beside the empty part, with all moves marked. No branch admits infinitely
many moves. The budget is part of the environment state and can differ
between witnesses.

## Whole threads and actual pools

[`Atom`](../../../Silmaril/SSA/MergeRuns/Atomic/Defs.lean) describes one
nonfaulting action with no fresh names and one residual tree and part
for all steps. It may block if the result does not fit. Given two such
actions and a shortcut with the same endpoints, [`Atom.drop` and
`.insert`](../../../Silmaril/SSA/MergeRuns/Atomic/Thms.lean) compare
**all** observations and reachable faults in their respective directions.
Deletion bounds the supports of the initial and final parts by `D`.
Insertion uses the intersection condition. The proof includes waiting
at the intermediate part forever. `Atom.agreeNom` yields the original
nominal comparison. Its four clauses alone do not record faults.

The [pool API](../../../Silmaril/SSA/MergeRuns/Pool/Thms.lean) uses
`threadEnv` with a persistent peer and an outer frame. With W1 and
the left invariant's frame field, `trace_of_pool` and `Trace.pool`
connect finite reachability to traces. `poolExits_iff`, `poolFault_iff`
and `poolDiv_iff` distinguish raw exits, faults of either thread and
may-divergence. Divergence can come from the left with the peer fixed,
a reachable peer at bottom, or infinitely many peer steps.

`Atom.pool` needs **no invariant on the shared suffix**. It preserves
all raw exits including their total names and worlds, reachable faults
even after either thread returns, and may-divergence. `Atom.inter` adds
a scheduler, equivariance, I8 and `Known` for both pools. It gives
`out` equality in both orders, including when a fault masks other
outcomes. The proof uses [SpawnLaws](../../../Silmaril/SSA/SpawnLaws/Thms.lean)
and [FixedFrame](../../../Silmaril/SSA/FixedFrame/Thms.lean).

## Two heap tests from §7.6

1. [`write_free_pool`](../../../Silmaril/SSA/MergeRuns/Standard/Thms.lean)
   drops a write immediately before a free of the same owned cell. The
   write leaves its domain unchanged. The suffix may be any tree supported
   by the known names. Choosing another free gives `double_free`, a
   reachable fault on both sides for every peer.
2. [`valley_trace`](../../../Silmaril/SSA/MergeRuns/Valley/Thms.lean)
   runs a wildcard exhale and specified inhale beside the source test
   of `l ↦ 0`. The test inhales **and exhales** the exact cell. The
   writer's parts are `[l ↦ old, emp, l ↦ v]`. The peer's frames are
   `[emp, l ↦ 0, emp]`. Removing the empty part fails `Cov`.
   `refill_exit` realizes the complete pool exit and `refill_safe`
   excludes faults. `write_no_exit` rules out every schedule of the
   atomic write. `write_stalls` excludes fault and divergence there.
   `refill_ne_write` separates the actual scheduler outputs even when
   `v = old`.

For the typed failures of exhale-inhale, write-refill and havoc-write
using a peer that **keeps** the cell, see
[HeapInterference](https://github.com/hiloopai/silmaril-lean/blob/badb8fb00c3c7807b99394051b14d720fc16205c/docs/projects/compilers/ssa-heap-interference.md).
Krishnaswami's positive laws retain their own hypotheses in
[Std/HeapAlong](../../../Silmaril/SSA/Krishnaswami/Std/HeapAlong/Thms.lean)
and the `Par/GhostAlong*` headers, including
[availability for peaks](../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongPeak/Thms.lean)
and [havoc](../../../Silmaril/SSA/Krishnaswami/Par/GhostAlongHavoc/Thms.lean).
The general path theorem permits fresh names. The whole-thread shortcut
theorem does not discharge arbitrary allocating or nondeterministic
equations. In particular, commuting havoc past allocation, fairness,
ghost erasure and unrestricted contextual equivalence are outside these
claims.

## Public clients

Save this first block as `Prefix.lean` to move a divergent suffix across
a finite edit.

```lean
import Silmaril.SSA.MergeRuns.Thms

open SSA SSA.Nom SSA.Machine SSA.MergeRuns

example {S : ActSig.{0}} {W X : Type} [NomSepAlg ℕ W] [Nominal ℕ X]
    [∀ k, Nominal ℕ (S.Arg k)] [∀ k, Nominal ℕ (S.Ret k)]
    {M : Machine ℕ S W} {E : SSA.Env ℕ W} [MulAction (FinPerm ℕ) E.Q]
    {D B N : Finset ℕ} {c d e : Tree S.R X} {h i k : W} {q r : E.Q}
    {qs : List E.Q} {ms : List (Finset ℕ × Bool)}
    (run : Trace M E D c h q B N e k r [h, i, k] qs ms)
    (hI : M.NoInvent) (hW : NomSepAlg.W1 ℕ W) (known : AKnown E D d h q)
    (short : Path M d h B e k [h, k]) (le : room i ⊆ room h)
    (tail : M.ADiv E (D ∪ B ∪ N) e k r) : M.ADivAt E D d h q r :=
  (run.drop (pre := []) (tl := []) hI hW known short (.inl le)).runs.divAt tail
```

Save the next block as `Client.lean` to exercise the two heap tests and
compare finite and infinite interference with the same frames.

```lean
import Silmaril.SSA.MergeRuns.Valley.Thms

open SSA SSA.Std SSA.MergeRuns SSA.SepAlg
open Silmaril.SSA.SpawnLaws (PoolFault)

example :
    let I := model ℕ
    let h := Heap.single (42 : ℕ) (.num 7)
    I.Mt.out (I.sch.inter (refillCell 42 (.num 9)) (testCell 42)) h ≠
      I.Mt.out (I.sch.inter (writeT 42 (.num 9)) (testCell 42)) h :=
  refill_ne_write 42 (.num 7) (.num 9)

example (t : (model ℕ).T PUnit) :
    PoolFault (model ℕ).Mt false {42}
      ((writeT 42 (.num 9)).bind fun _ => (freeT 42).bind fun _ => freeT 42)
      t (Heap.single 42 (.num 7)) :=
  (double_free (w := Heap.single (42 : ℕ) (.num 7)) (l := 42) (by simp) (.num 9) {42} t).1

example (f : ℕ → Heap ℕ) (c : (model ℕ).T PUnit) :
    ¬ (model ℕ).Mt.AInfs (countdown f) ∅ c emp (0, none) :=
  countdown_not_infs _ f ∅ c emp (0, none)

-- Remove the finite budget. Now the same frames admit infinitely many marked moves.
def stream (f : ℕ → Heap ℕ) : SSA.Env ℕ (Heap ℕ) where
  Q := ℕ
  frame := f
  move i N acc j := N = ∅ ∧ acc = true ∧ j = i + 1

example (f : ℕ → Heap ℕ) (c : (model ℕ).T PUnit) :
    (model ℕ).Mt.AInfs (stream f) ∅ c emp (0 : ℕ) := by
  have fit (i : ℕ) : (stream f).Fits emp i := ⟨_, join_comm (join_emp _)⟩
  apply (infs_iff (fit 0)).mpr
  refine ⟨fun _ _ h _ => h = emp, rfl, ?_⟩
  rintro D d _ i rfl
  let j := Nat.succ i
  have m : (stream f).move i ∅ true j := ⟨rfl, rfl, rfl⟩
  refine ⟨∅, ∅ ∪ ∅, d, emp, j, [emp], [i, j], [(∅, true)], ∅, ?_, by simp, rfl⟩
  exact .move (fit i) m (join_comm (join_emp _)) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (.refl _ _ (fit j))
```

Run these commands at the repository root with the pinned toolchain.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.MergeRuns.Valley.Thms
lake env lean -DwarningAsError=true Prefix.lean
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.MergeRuns.Valley.Thms
```
