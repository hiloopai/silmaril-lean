# When deterministic pool refinement reverses

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.5(ii–iii)
and 4.13, revision `1df3cb17934d33043540b19d20eeca6dc938c1b3`.
See the [attribution notice][credit] and [SC release][release].
The order, conjecture, machine semantics and one-token example are his.
The proofs about open pools below are independent Silmaril extensions.

**The comparison reverses, including when the upper program allocates.**
In [`rigid_runs`][api], if `c ≤ thrF b` in Krishnaswami's [`Pool.LeR`][r0],
then `thrF b ≤ c` at the same part, stop post and known names. The
theorem preserves both run triples and all five observations. The lower
tree may use any thread instruction. The upper tree `b` is a machine
tree with no thread nodes.

## Hypotheses and entry points

* Use an infinite supply of names, the support law W1, an equivariant
  machine with `NoInvent`, and equivariant formula interpretation.
  Only the actions in `b` must satisfy `PersAct`. Local actions (I9)
  suffice. The order supplies support of both trees and quantifies
  over **every** named observer and fitting start. No monotonicity of
  the stop post is needed.
* `M.psiDet X s b p.1` asks for one outcome in every frame. The proof
  uses only `M.OneOut b p.1` in the empty frame. This excludes faults.
  If there is an exit, the unique output is a nominal class of the
  **pair of reply and final owned state**. Concrete names, intermediate
  steps and the number of forgotten names need not be unique.
* “Always ends” has the run reading of §4.5(iii).
  [`NoFault.RunTotal`][total] with `Set.univ` excludes autonomous
  divergence and joint deadlock after any finite prefix. It allows
  infinitely many marked observer moves. It requires no fairness.

The [main header][api] offers the following ways to use the result.

| What is known | Entry point |
| --- | --- |
| Run totality and `Ψ_det` | `rigid_runs` for `LeR`, `rigid` for the [no-fault order][nf] |
| Only the owned `OneOut`, run totality and support | `reverse` on any common domain with the joint dead test |
| Local upper actions, no blocking or divergence on the part | `total_of_local` uses fault freedom, supplied by `Ψ_det`. `rigid_of_local` combines the two steps. |
| I0 (no defined action has an empty outcome set) | `total_of_progress` uses fault freedom and no divergence on the part. With `Ψ_det`, one finite exit suffices in `rigid_of_exit`. |
| I0 and total-mode safety of the **lift** | `total_of_typed` derives run totality via `SafeDTotRev.not_diverges_cut`. |
| A run-total upper unit equal to the lift in the five-clause no-fault order | `equiv_of_le` gives equality to that unit. |
| Both sides revised-safe, including the fifth comparison | `detU` recovers the released deterministic unit predicate with the same base witness. |

For joint deadlock alone, [I0 and run validity suffice for a base tree](base-progress.md).
The example there allocates forever, so this weaker conclusion cannot
supply the termination premise for reversal.

## Why fresh names do not obstruct the schedule

1. Totality descends by divergence and deadlock transfer. An observer
   that can halt at a chosen endpoint detects a live pool with no
   internal step. Hence every finite prefix has an autonomous
   completion. Freeze the observer from the start and apply end
   inclusion to a lower completion. [`finish`][api] gives a common
   concrete outbox, including the original tokens and table.
2. Keep the lower pool completed while the upper one runs. An upper
   step may change its prospective completion. A move before return
   may change the table and the observer. Use Krishnaswami's segment
   bridge to obtain a base exit from each prospective completion,
   with private names disjoint from a support of its table and observer.
3. [Align the two outputs][align] by permuting each separately while
   fixing its external support. Choose the common presentation fresh
   for the next move. The completed pool then fits both before and
   after that move. [Replay][replay] uses the released simulations
   for more and fewer known names and preserves the acceptance mark.
4. [`schedules`][api] undoes the accumulated permutation on the
   entire finite witness. Coverage preserves the **exact observer
   endpoint**, and ends preserve the **exact configuration** as well.
   The final sets of known names may differ. For infinite interaction,
   the proof matches marked moves coinductively. No name has to be
   chosen fresh for an infinite future.

## Two tests and the limit of the result

[Standard allocation][alloc] uses the heap action of
`lean/SSA/SC/Std/{Model,Specs}.lean`. `allocation_finish` gives an
autonomous lower run returning an address outside the starting known
set, with the heap updated at precisely that address. `fresh_run`
supplies a fitting start on the empty heap with arbitrary finite reservations.

[`strict_divergent`][sharp] lifts `lean/SSA/SC/Thread/DetCounterDiv.lean`
to `Pool.LeR`. Bottom is strictly below a program that gives up a
token and then diverges. Both are run-valid. The upper program has
`Ψ_det` but enables the observer to take the token. This refutes
reversal **at that bound** without termination. The
[two-cell choice](divergent-choice.md) gives a strict comparison
on the standard heap. It also corrects a separate claim in §4.5(ii).
The choice itself is a deterministic representative under `Ψ_det`,
even though different prefixes free different cells.

The earlier [base-tree reversal][base] compares two machine trees
along frames. The new result concerns the five pool clauses. It neither
turns run validity into tree safety nor infers totality for arbitrary
open waits from total-mode typing. See the [thread laws](thread-axioms.md)
for examples of joint deadlock. Likewise, the partial safety
proved for [guarded atomic RA derivations](mixed-derivations.md)
is insufficient to discharge the termination premise.

## Reproduce

From the repository root, build the two example headers. They import
the main theorem header. Save the Lean block as `/tmp/PoolClient.lean`.

```sh
T=Silmaril.SSA.Refinement.DeterministicPools
make check CHECK_TARGETS="+$T.Allocation.Thms +$T.Sharpness.Thms"
lake env lean -DwarningAsError=true /tmp/PoolClient.lean
lake env leanchecker --fresh "$T.Allocation.Thms"
lake env leanchecker --fresh "$T.Sharpness.Thms"
```

```lean
module
import Silmaril.SSA.Refinement.DeterministicPools.Allocation.Thms
import Silmaril.SSA.Refinement.DeterministicPools.Sharpness.Thms

open SSA Nom Pool Refinement DeterministicPools
open scoped ProdAlg

-- A terminating local upper program, with an unrestricted lower tree.
example {A W F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
    [NomSepAlg A W] [Nominal A F] [Nominal A X]
    [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A S W} {sem : F → Set (Part A W F)}
    {Sp : Finset A → Set (Part A W F)} {D : Finset A} {p : Part A W F}
    {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}
    (w1 : NomSepAlg.W1 A W) (eqv : M.Equivariant) (inv : M.NoInvent)
    (fs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (loc : Machine.Acts M.LocalAct b) (det : M.psiDet X D b p.1)
    (nb : ¬ M.Blocked b p.1) (nd : ¬ M.Diverges b p.1)
    (le : Pool.LeR M sem Sp D c (Tree.thrF b) p) :
    Pool.EquivR M sem Sp D c (Tree.thrF b) p :=
  let hs := supports_base (RunOrder.domain le.valid').supports
  let total := total_of_local w1 loc hs (Machine.psiDet_safe det) nb nd (sem := sem) (Sp := Sp)
  ⟨le, rigid_runs w1 (loc.mono (fun _ h => h.persAct)) eqv inv fs det total le⟩

-- Store an address in a fresh heap cell. The new address avoids the
-- stored address, the thread id and any additional reserved names.
example {A : Type} [DecidableEq A] [Infinite A] (a t : A) (R : Finset A) :
    let v : Val A := .name a
    let D := insert t (R ∪ supp v)
    let p : Part A (Heap A) PUnit := (SepAlg.emp, SepAlg.emp)
    let E := (SSA.Env.triv A (Heap A)).pool PUnit A
    let b := Tree.op (⟨.alloc, v⟩ : (SSA.Std.asig A).Act)
    ∃ x K, x ∉ D ∧ (sys (SSA.Std.mach A) (fun _ => Set.univ) E).SReach
      (D, Cfg.one Tbl.nil t (Tree.thrF b) p none, PUnit.unit)
      (K, Cfg.oneRet Tbl.nil t x (p.1.set x v, p.2) none, PUnit.unit) :=
  fresh_run (.name a) t R

#check fresh_run (.name (7 : ℕ)) 0 {1, 2}

#print axioms SSA.Refinement.DeterministicPools.rigid_runs
#print axioms SSA.Refinement.DeterministicPools.schedules
#print axioms SSA.Refinement.DeterministicPools.fresh_run
#print axioms SSA.Refinement.DeterministicPools.strict_divergent
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-run-safety.md
[r0]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[nf]: no-fault.md
[total]: ../../../../Silmaril/SSA/Refinement/NoFault/Domain/Defs.lean
[api]: ../../../../Silmaril/SSA/Refinement/DeterministicPools/Thms.lean
[alloc]: ../../../../Silmaril/SSA/Refinement/DeterministicPools/Allocation/Thms.lean
[sharp]: ../../../../Silmaril/SSA/Refinement/DeterministicPools/Sharpness/Thms.lean
[align]: ../../../../Silmaril/Proofs/SSA/Refinement/DeterministicPools/Output.lean
[replay]: ../../../../Silmaril/Proofs/SSA/Refinement/DeterministicPools/Replay.lean
[base]: ../../../../Silmaril/SSA/Krishnaswami/Thread/DetTotal/Thms.lean
