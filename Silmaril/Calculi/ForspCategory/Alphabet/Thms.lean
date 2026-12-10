module

public import Silmaril.Calculi.ForspCategory.Alphabet.Defs

/-! # Functorial renaming and the core code image -/

public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp

variable {A B C : Signature}

@[simp] theorem rename_id (p : A.Code) : rename (𝟙 A) p = p := by
  apply Subtype.ext
  change p.val.map (Map.id (W := Unit)).obj = p.val
  simp [show (Map.id (W := Unit)).obj = id from funext Map.id_obj]

theorem rename_comp (σ : A ⟶ B) (τ : B ⟶ C) (p : A.Code) :
    rename (σ ≫ τ) p = rename τ (rename σ p) := by
  apply Subtype.ext
  change p.val.map (τ.map.comp σ.map).obj = (p.val.map σ.map.obj).map τ.map.obj
  simp [Function.comp_def]

theorem rename_body (σ : A ⟶ B) (p : A.Code) :
    (rename σ p).body = σ.map.obj p.body :=
  (σ.map.obj_list p.val).symm

end Silmaril.Calculi.ForspCategory
