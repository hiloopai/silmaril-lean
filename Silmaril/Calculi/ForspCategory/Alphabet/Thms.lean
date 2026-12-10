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

@[simp] theorem rename_quote (σ : A ⟶ B) (v : Obj A.S A.D A.P) :
    rename σ (Program.quote v) = Program.quote (σ.map.obj v) := by
  apply Subtype.ext
  change [Obj.sym (σ.map.sym A.quote), σ.map.obj v] = [Obj.sym B.quote, σ.map.obj v]
  rw [σ.quote]

theorem rename_body (σ : A ⟶ B) (p : A.Code) :
    (rename σ p).body = σ.map.obj p.body :=
  (σ.map.obj_list p.val).symm

theorem renamingFunctor_id (A : Signature) : renamingFunctor (𝟙 A) = 𝟭 A.programs := by
  apply Functor.hext
  · rintro ⟨⟩; rfl
  · rintro ⟨⟩ ⟨⟩ f; exact heq_of_eq (rename_id f)

theorem renamingFunctor_comp (σ : A ⟶ B) (τ : B ⟶ C) :
    renamingFunctor (σ ≫ τ) = renamingFunctor σ ⋙ renamingFunctor τ :=
  Functor.hext (fun _ => rfl) (fun _ _ p => heq_of_eq (rename_comp σ τ p))

end Silmaril.Calculi.ForspCategory
