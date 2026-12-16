module

public import Silmaril.SSA.MixedDerivations.Current.Thms

/-! Lift assertions about heaps with protocol cells to Neel Krishnaswami's
history model. Keep cells and all thread tokens unchanged. -/

@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]

noncomputable def project (p : Atomic.APart 𝔸 F L) : Part 𝔸 (State 𝔸 F) L :=
  (logical p.1, p.2)

/-- Thread and lock formulas at a view. Owned histories must be current. -/
def meaning (sem : L → Set (Part 𝔸 (State 𝔸 F) L)) : RSem 𝔸 (Atomic.CMem 𝔸 F) L :=
  fun φ V => {p | project p ∈ sem φ ∧ Current V p.1}

/-- Knowledge required at a typed continuation. -/
def Known (D : Finset 𝔸) (V : RA.View 𝔸) (p : Atomic.APart 𝔸 F L) : Prop :=
  Current V p.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) p ⊆ D

variable {a b p : Atomic.APart 𝔸 F L} {V : RA.View 𝔸} {D D' : Finset 𝔸}

theorem project_join (h : Join a b p) : Join (project a) (project b) (project p) :=
  ⟨logical_join h.1, h.2⟩

theorem project_perm (π : FinPerm 𝔸) (a : Atomic.APart 𝔸 F L) :
    project (π • a) = π • project a :=
  Prod.ext (Prod.ext (erase_smul π a.1.1) rfl) rfl

theorem Known.grow (h : Known D V p) (hd : D ⊆ D') : Known D' V p :=
  ⟨h.1, h.2.1.trans hd, h.2.2.trans hd⟩

theorem known_join (hj : Join a b p) : Known D V p ↔ Known D V a ∧ Known D V b := by
  unfold Known
  rw [current_join hj.1, Atomic.cpart_w1 _ _ _ hj, Finset.union_subset_iff]
  tauto

end Silmaril.SSA.MixedDerivations
