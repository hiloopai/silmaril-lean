module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostStage.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageErase.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

/-- **The erasure of a memory with cells**: the memory erased, the cells kept. -/
noncomputable def eraseC (m : CMem 𝔸 Fam) : StW 𝔸 Fam := ((over 𝔸).erase m.1, m.2)

theorem eraseC_smul (π : FinPerm 𝔸) (m : CMem 𝔸 Fam) : eraseC (π • m) = π • eraseC m :=
  Prod.ext ((over 𝔸).erase_smul π m.1) rfl

theorem eraseC_join {m₁ m₂ m : CMem 𝔸 Fam} (h : Join m₁ m₂ m) :
    Join (eraseC m₁) (eraseC m₂) (eraseC m) :=
  ⟨(over 𝔸).erase_join h.1, h.2⟩

/-- Two memories with cells have a product if their erasures have. -/
theorem join_of_eraseC {m₁ m₂ : CMem 𝔸 Fam} {w : StW 𝔸 Fam}
    (h : Join (eraseC m₁) (eraseC m₂) w) : ∃ m, Join m₁ m₂ m ∧ eraseC m = w := by
  obtain ⟨m, hj, e⟩ := (over 𝔸).join_of_erase h.1
  exact ⟨(m, w.2), ⟨hj, h.2⟩, Prod.ext e rfl⟩

/-- A memory with cells over a product is a product of memories over the factors. -/
theorem eraseC_split {m : CMem 𝔸 Fam} {w₁ w₂ : StW 𝔸 Fam} (h : Join w₁ w₂ (eraseC m)) :
    ∃ m₁ m₂, Join m₁ m₂ m ∧ eraseC m₁ = w₁ ∧ eraseC m₂ = w₂ := by
  obtain ⟨a, b, hj, e1, e2⟩ := (over 𝔸).erase_split h.1
  exact ⟨(a, w₁.2), (b, w₂.2), ⟨hj, h.2⟩, Prod.ext e1 rfl, Prod.ext e2 rfl⟩

/-- In one way only. -/
theorem eraseC_split_unique {m m₁ m₂ m₁' m₂' : CMem 𝔸 Fam} (h : Join m₁ m₂ m)
    (h' : Join m₁' m₂' m) (e : eraseC m₁ = eraseC m₁') : m₁ = m₁' :=
  Prod.ext ((over 𝔸).erase_split_unique h.1 h'.1 (congrArg Prod.fst e))
    (congrArg (fun w : StW 𝔸 Fam => w.2) e)

theorem supp_eraseC (m : CMem 𝔸 Fam) : supp (𝔸 := 𝔸) (eraseC m) ⊆ supp m := by
  rw [show supp (𝔸 := 𝔸) (eraseC m) = supp ((over 𝔸).erase m.1) ∪ supp m.2 from supp_prod _ _,
    show supp (𝔸 := 𝔸) m = supp m.1 ∪ supp m.2 from supp_prod _ _]
  exact Finset.union_subset_union ((over 𝔸).supp_erase m.1) subset_rfl

/-- **The view is current for a memory with cells**: it is current for the memory, and it has
the first timestamp of each cell. -/
def CurC (V : RA.View 𝔸) (m : CMem 𝔸 Fam) : Prop :=
  (over 𝔸).Cur V m.1 ∧ ∀ l c, m.2.val l = some c → c.t0 ≤ V.ts l

theorem curC_mono {V V' : RA.View 𝔸} {m : CMem 𝔸 Fam} (h : CurC V m) (hV : V ≤ V') :
    CurC V' m :=
  ⟨(over 𝔸).cur_mono h.1 hV, fun l c e => (h.2 l c e).trans (hV l)⟩

end Atomic

end RAV

end SSA
