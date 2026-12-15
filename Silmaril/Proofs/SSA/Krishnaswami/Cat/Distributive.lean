module

public import Silmaril.SSA.Krishnaswami.Cat.Distributive.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Distributive.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

theorem proof_desc_ext {A B C : V} {h h' : A ⊕ₒ B ⟶ C} (hl : inl A B ≫ h = inl A B ≫ h')
    (hr : inr A B ≫ h = inr A B ≫ h') : h = h' := by
  have key : snd (𝟙_ V) (A ⊕ₒ B) ≫ h = snd (𝟙_ V) (A ⊕ₒ B) ≫ h' :=
    case_ext (by rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, hl])
      (by rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, hr])
  have h₁ := congrArg (fun k => lift (toUnit _) (𝟙 (A ⊕ₒ B)) ≫ k) key
  simpa using h₁

end Distributive

end SSA
