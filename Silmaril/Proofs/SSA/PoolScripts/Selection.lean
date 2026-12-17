module

public import Silmaril.SSA.PoolScripts.Defs

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

variable {v v' : Apart S E} {u₀ u₁ : Whole S E}

variable {σ σ' : Cfg A S W F X} {out : Finish A S W F X} {n : ℕ}

omit [DecidableEq A] [Infinite A] in
private theorem mix {Y : Type u} (keep : A → Bool) (m : FMap A Y) :
    Mix m (mask keep m) (mask (!keep ·) m) := by
  intro a
  cases h : keep a <;> simp [mask, h]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem split (keep : A → Bool) (σ : Cfg A S W F X) : Split σ (select keep σ) (others keep σ) := by
  refine ⟨rfl, rfl, mix keep _, mix keep _, ?_, ?_, mix keep _, join_comm (join_emp _)⟩
  · intro a ha
    cases h : keep a <;> simp [select, others, mask, h] at ha ⊢
  · intro a ha
    cases h : keep a <;> simp [select, others, mask, h] at ha ⊢

private theorem right_support {Y : Type u} [MulAction (FinPerm A) Y] {m m₁ m₂ : FMap A Y}
    (hm : Mix m m₁ m₂) (hs : Supports (↑D : Set A) m) : Supports (↑D : Set A) m₂ := by
  have hd := hm.dom_right.trans (FMap.dom_subset_of_supports hs)
  intro π fix
  apply FMap.ext_val
  funext a
  rw [FMap.smul_val]
  by_cases ha : a ∈ D
  · have hi : π⁻¹ a = a := (congrArg π⁻¹.toPerm (fix a ha)).symm.trans (FinPerm.inv_apply_self _ _)
    rw [hi]
    cases he : m₂.val a with
    | none => rfl
    | some y => exact congrArg some (FMap.supports_val hs (hm.right he) π fix)
  · have hi : π⁻¹ a ∉ D := fun h => ha ((FinPerm.apply_inv_self π a).symm.trans (fix _ h) ▸ h)
    rw [FMap.val_eq_none (mt (@hd _) hi), FMap.val_eq_none (mt (@hd _) ha)]
    rfl

variable [MulAction (FinPerm A) E.Q]

theorem start_split {σ₁ σ₂ : Cfg A S W F X} {a : E.Q} (hk : Known E D σ a)
    (hs : Split σ σ₁ σ₂) (hrest : Supports (↑D : Set A) σ₂.rest) (hf : Fits sem σ (E.part a)) :
    ∃ g, JRel sem E (D, σ, a) (D, σ₁, (σ₂, g, a)) ∧
      Supports (↑D : Set A) (σ₂, g, a) ∧ Fits sem σ₁ g := by
  obtain ⟨_, hz⟩ := hf
  obtain ⟨g, hg⟩ := hs.side_exists hz.prod
  obtain ⟨_, hp, ho, _, ht⟩ := Cfg.supports_iff.mp hk.pool
  have hs₂ : Supports (↑D : Set A) σ₂ := Cfg.supports_iff.mpr
    ⟨hs.nil.symm ▸ Tbl.supports_nil, right_support hs.pool hp, right_support hs.out ho,
      hrest, right_support hs.tok ht⟩
  have frame := supports_mono (hk.env.supp_part (Finset.Subset.refl D) hk.state) (supp_supports _)
  exact ⟨g, .mk hs hg ⟨_, hz⟩ (Finset.Subset.refl _) (Cfg.ids_subset hs₂),
    supports_pair hs₂ (supports_pair (Cfg.supports_prod hs₂ frame hg) hk.state),
    _, hs.fitsAt_left hg hz⟩

theorem start (keep : A → Bool) {a : E.Q} (hk : Known E D σ a) (hf : Fits sem σ (E.part a)) :
    ∃ g, JRel sem E (D, σ, a) (D, select keep σ, (others keep σ, g, a)) ∧
      Supports (↑D : Set A) (others keep σ, g, a) ∧ Fits sem (select keep σ) g := by
  exact start_split hk (split keep σ) (Cfg.supports_iff.mp hk.pool).2.2.2.1 hf

end SSA.PoolScripts.Proofs
