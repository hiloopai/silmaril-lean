# Reordering local regions in an open SC pool

**Neel Krishnaswami**, [*ssa-v2*][notice], revision
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
The two source locations are `notes/concurrent/equations.md` §4.12
(blob `bd50ae3a4496707ed54ad492f2c4f632fbebcccb`) and
`notes/concurrent/refinement.md` §§4.3, 4.11–4.12
(blob `041188afdbbe691886434d74f2f4a221e96da4f2`).

**A parent’s total local prefix can run before the fork.** The two programs
agree in the [five-observation order][order]. Both must be supported and
free of reachable local faults at every admissible start. Only the moved
region needs a proof in the total mode.

## Proof index

Names below are in `SSA.Refinement.Reorder`.

| Source obligation | Checked result |
| --- | --- |
| O1, moving one action before a run of other threads | [`local_first`][local] uses fit, knowledge support and `NoFault.Free` for the pool. It needs no nodewise safety for the siblings or the continuation. |
| O2–O3, the additional observation | [`First.dead`][first] moves the entire prefix before **any** run to a dead state. The final configuration and observer state are identical. The finite set of known names can change. `First.runs` includes the old observations, including divergence and infinite marked runs. |
| O3, fork-past | [`fork_past`][past] compares a fork with a parent starting at `d` to `d` followed by that fork. It proves both directions for arbitrary named observers, tables, principal tokens and fitting starts. |
| Is locality sufficient? | [`Boundary.fails_without_totality`][negative] refutes even finite refinement in the early-to-late direction. Both programs belong to the proposed domain. [`Boundary.child_result`][negative] exhibits a two-step run with a fresh child’s result. |

## Hypotheses and scope

W1 makes support of a resource product the union of the two supports.
The machine is equivariant, invents no names and has persistent actions.
The interpretation of formulas is equivariant. `Machine.Acts (M.LocalNode Fml)`
requires the moved region to use only local base actions. For **each**
split `pc * pp = p` with `pc ∈ sem P`, fork-past requires
`SafeDTotRev True` for the parent prefix at `pp`, before adding the
fresh handle. Its continuation may depend on the child id and the
prefix result. The theorem takes the empty principal stop post as in
the released rule. The child need not satisfy a return post.

The proof adapts Krishnaswami’s `PoolAdvance`, `PoolAdvanceRun`,
`PoolLocalFirst`, `PoolShows`, `PoolLawForkFirst` and
`PoolLawForkPast` under `lean/SSA/SC/Thread/`. See the [local scheduling][oldloc]
and [fork-past][oldpast] headers. The new argument for dead endpoints
splits the selected thread from the pool. If it never steps, it is
still at its total base action, contradicting the [waiting criterion][wait].
Otherwise its first action can be replayed at the front. The split
determines the whole final configuration. Equivariance restores the
observer endpoint after fresh-id renaming. No fairness is imposed.

In the counterexample the parent prefix is bottom, which has no
nonlocal action. Forking first permits the child to return. Running
the parent first prevents the fork. [Outbox recording][outbox] makes
the difference observable. This obstruction concerns the fault-only
domain, which admits returning children. It does not refute the typed
law. The results here concern local scheduling and fork-past. They
leave general sequencing and loop congruence separate.

## Reproduce

Save the Lean block as `Client.lean` outside the library.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.Refinement.Reorder.Boundary.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.Reorder.Boundary.Thms
```

```lean
module

import Silmaril.SSA.Refinement.Reorder.Boundary.Thms

open SSA SSA.Refinement SSA.Pool SSA.Machine.DetCounter
open SSA.Refinement.Observations.Examples
attribute [local instance] parts tokens

-- Partial typing of the two composites suffices for the domain premises.
example (cc d : Program) (r : ℕ → PUnit → Program)
    (localD : Machine.Acts ((mach ℕ).LocalNode PUnit) d)
    (total : ∀ pc pp : Part ℕ World PUnit, pc ∈ sem .unit → SepAlg.Join pc pp owned →
      ∃ lvl Q Sp m O, (mach ℕ).SafeDTotRev True sem lvl Q Sp ∅ d pp m O) :
    let x : Program := SSA.Tree.node ⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩ (fpK cc d r)
    let y := d.bind fun z => SSA.Tree.node ⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩ (fpR cc r z)
    (mach ℕ).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) ∅ x owned →
    (mach ℕ).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) ∅ y owned →
    NoFault.EquivS (mach ℕ) sem (fun _ => ∅) ∅ x y owned := by
  intro x y hx hy
  exact Reorder.fork_past tok_w1 mach_equivariant mach_noInvent mach_persAct
    sem_equivariant localD total (NoFault.Domain.of_safe hx) (NoFault.Domain.of_safe hy)

example : ¬ NoFault.LeS (mach ℕ) sem (fun _ => ∅) ∅
    Reorder.Boundary.early Reorder.Boundary.late owned :=
  fun h => Reorder.Boundary.fails_without_totality.2.2.2 h.shows.finRev

#print axioms Reorder.local_first
#print axioms Reorder.fork_past
#print axioms Reorder.Boundary.fails_without_totality
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: no-fault.md
[local]: ../../../../Silmaril/SSA/Refinement/Reorder/Thms.lean
[first]: ../../../../Silmaril/SSA/Refinement/Reorder/Defs.lean
[past]: ../../../../Silmaril/SSA/Refinement/Reorder/Past/Thms.lean
[negative]: ../../../../Silmaril/SSA/Refinement/Reorder/Boundary/Thms.lean
[oldloc]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolLocalFirst/Thms.lean
[oldpast]: ../../../../Silmaril/SSA/KrishnaswamiB387/Thread/PoolLawForkPast/Thms.lean
[wait]: localoutcomes.md
[outbox]: outbox.md
