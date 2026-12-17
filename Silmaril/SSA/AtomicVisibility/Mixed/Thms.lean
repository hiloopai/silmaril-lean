module

public import Silmaril.SSA.AtomicVisibility.Mixed.Defs
public import Silmaril.SSA.AtomicVisibility.Runs.Thms
public import Silmaril.SSA.MixedSafety.Stage.Thms
import Silmaril.Proofs.SSA.AtomicVisibility.Mixed

/-! Prior visibility for restrictions of Neel Krishnaswami's mixed RA stage. -/

public section

namespace SSA.AtomicVisibility.Mixed

open Nom SepAlg RAV RAV.Atomic Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {A F L X I : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  [Nominal A X] {El : I → Type} [∀ i, Nominal A (El i)]
  {sem : RSem A (CMem A F) L} {app : F → Val A → L} {E : XFam A (Atomic.asig A) (CMem A F) L}
  {r : Restricts sem app E} {Q : RPostQ A (CMem A F) L X} {Sp : RPostS A (CMem A F) L}
  {g : APart A F L} {w : Accounting.Assignment A F L X (signature A F El)}
  {cfg' : St A (signature A F El) X × Views A} {m' : Mem A} {B : Finset A}

/-- Lift a fresh physical step, preserving the restricted clauses and coverage. -/
theorem step (hQ : ∀ s t, s ⊆ t → Q s ⊆ Q t) (hSp : ∀ s t, s ⊆ t → Sp s ⊆ Sp t)
    (fit : Fits r Q Sp g w) (hs : RPoolStep (pool A F El) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Linked r Q Sp g w B u ∧ u.cfg = cfg' ∧ u.mem = m' :=
  Proofs.step hQ hSp fit hs fresh

/-- Lift any finite RA path. One permutation accounts for fresh names in both
the physical configuration and memory. -/
theorem reaches (hQ : ∀ s t, s ⊆ t → Q s ⊆ Q t) (hSp : ∀ s t, s ⊆ t → Sp s ⊆ Sp t)
    (fit : Fits r Q Sp g w) (run : RPoolReaches (pool A F El) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : Accounting.Assignment A F L X (signature A F El)),
      Machine.Chain (Linked r Q Sp g) w B u ∧ u.cfg = π • cfg' ∧ u.mem = π • m' :=
  Proofs.reaches hQ hSp fit run

/-- Recover the strengthened invariant at the end of a compatible path. -/
theorem chain {u : Accounting.Assignment A F L X (signature A F El)}
    (path : Machine.Chain (Linked r Q Sp g) w B u) (fit : Fits r Q Sp g w) : Fits r Q Sp g u := by
  induction path with
  | refl => exact fit
  | step link _ ih => exact ih link.2.2.2.2

end SSA.AtomicVisibility.Mixed
