module

public import Silmaril.SSA.BasePreservation.IsolatedCell.Defs
import Silmaril.Proofs.SSA.BasePreservation.IsolatedCell.Allocation
import Silmaril.Proofs.SSA.BasePreservation.IsolatedCell.Reduction

/-! # Incoming pointers and isolated cells in base weakening

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/comparisons/base-isolated-cell.md`.
-/

public section
namespace SSA.BasePreservation.IsolatedCell
open Nom Ref SSA.Std BaseStructure Standard Escape Parameters ProtectedNames
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)} {P : Assn (model N) Γ} {R : Assn (model N) Δ}
  {γ : (model N).env Γ} {a : (model N).ty A} {w : Heap N} {y : N}

/-- Isolation permits a self-pointer, but no incoming link from another key. -/
theorem isolated_iff {X : Type} [Nominal N X] {v : X} :
    Isolated y v w ↔ y ∈ w.dom ∧ y ∉ supp v ∧ ∀ b, b ≠ y → w.val b ≠ some (.name y) :=
  Proofs.isolated_iff

/-- Check any one admitted fresh output at these parameters. No typing is needed. -/
theorem hidden_iff (q : NoChoice Q) (hy : y ∉ supp γ) (h : w ∈ Q.sat ((γ, y), a)) :
    Hidden Q γ ↔ Isolated y a w :=
  Proofs.hidden_iff q hy h

/-- For a live witness, either the result or a pointer at a parameter name reveals the address. -/
theorem visible_iff (q : NoChoice Q) (hy : y ∉ supp γ) (h : w ∈ Q.sat ((γ, y), a))
    (live : y ∈ supp (a, w)) :
    ¬ Hidden Q γ ↔ y ∈ supp (𝔸 := N) a ∨ ∃ b ∈ supp γ, w.val b = some (.name y) :=
  Proofs.visible_iff q hy h live

variable (σ : Subst Γ Δ)

/-- Exact failure condition at one environment. The new context must expose an extra name
and the postcondition must allow an isolated private cell. -/
theorem detects_iff (δ : (model N).env Δ) (q : NoChoice Q) :
    Detects Q σ δ ↔ supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∨ ¬ Hidden Q ((model N).substEnv σ δ) :=
  Proofs.detects_iff σ δ q

/-- Classify the two fresh exits in the existing observable-exit criterion. -/
theorem separates_iff (q : NoChoice Q) :
    ExitGuard.Separates (freshExit (Q.substS σ.lift.lift)) ((freshExit Q).substS σ.lift) ↔
      ∀ δ, supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∨ ¬ Hidden Q ((model N).substEnv σ δ) :=
  Proofs.separates_iff σ q

/-! ## Restore all effect promises at the stronger exit -/

variable {r : RTm (model N) Δ (.arr A) .reg} {c : RTm (model N) Γ (.arr A) .reg}
  {m n : Mode} {ε φ η : Fx} {p : Code N Γ} {v : RTm (model N) Γ (.arr p.A) .reg}

/-- Check only enabled inputs. Keep the mode from the first proof and grade from the second.
No uniqueness hypothesis or code test. -/
theorem recover (ok : ∀ δ, (R.sat δ).Nonempty → Detects Q σ δ)
    (d : Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) φ) r R η))
    (e : Proven (.reg n (.arr A ((freshExit Q).substS σ.lift) φ) r R ε)) :
    Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) φ) r R ε) :=
  Proofs.recover σ ok d e

/-- For confined ghost commands, one typing at the old exit suffices. -/
theorem typed (hp : Footprints.Owned P) (q : NoChoice Q) (h : Check false c)
    (ok : ∀ γ, (P.sat γ).Nonempty → ¬ Hidden Q γ)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) ε) :=
  Proofs.typed σ hp q h ok d

/-- Keep the original producer equation even when a different term passes the confinement test. -/
theorem edited (e : ChangeExits.Edit p.c v) (h : Check false v)
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ) (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.edited σ e h ok d

theorem trial_edited (d : Proven (trial p)) (e : ChangeExits.Edit p.c v) (h : Check false v)
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ) : Proven (ProducerTest.fresh p) :=
  Proofs.trial_edited d e h ok

/-! ## Two disjoint cases for unrestricted S2 -/

/-- A failure in any judgment implies a uniform obstruction with just one new parameter. -/
theorem failure {j : Site.J N} (d : Proven j) (bad : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (p : Code N Γ), ProducerTest.Escaping p ∧ Remaining p ∧ Proven (trial p) ∧
      Proven (ProducerTest.equation p) ∧ ¬ Proven (ProducerTest.fresh p) :=
  Proofs.failure d bad

/-- The right-hand implication, on the two uniform classes of producers, remains open. -/
theorem residual_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), ProducerTest.Escaping p → Remaining p → Proven (trial p) → Proven (ProducerTest.fresh p) :=
  Proofs.residual_iff (N := N)

/-! ## Failure of the exit test alone does not refute S2 -/

variable (N) (k : ℕ)

/-- The private name escapes in the heap even though the producer returns unit. -/
theorem allocation_live : ProducerTest.Escaping (allocateOnly N k) :=
  Proofs.allocation_live N k

theorem allocation_trial : Proven (trial (allocateOnly N k)) :=
  Proofs.allocation_trial N k

/-- The exit guard fails at every additional location. -/
theorem allocation_blind (y : N) :
    ¬ Detects (allocateOnly N k).Q (Subst.ofRen (Ren.wk (A := Addr))) ((), y) :=
  Proofs.allocation_blind N k y

/-- The original rules nevertheless derive the comparison. -/
theorem allocation_comparison : Proven (ProducerTest.fresh (allocateOnly N k)) :=
  ProtectedNames.trial_edited (allocation_trial N k) (.same _) (.inl trivial)

end SSA.BasePreservation.IsolatedCell
