module

public import Silmaril.Calculi.ForspTypedCategory.Defs

/-! # Universal property of the category of definable functions -/

namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory

variable {D : Type*} [Category* D] {X Y : Extensional}

private noncomputable def representative (f : X ⟶ Y) : X.interface ⟶ Y.interface :=
  present f.property.choose

private theorem rep_act (f : X ⟶ Y) : (representative f).act = f.val :=
  f.property.choose_spec

private noncomputable def descend (F : Interface ⥤ D) (h : RespectsMeaning F) :
    Extensional ⥤ D where
  obj X := F.obj X.interface
  map f := F.map (representative f)
  map_id X := by
    rw [← F.map_id]
    exact h _ _ (rep_act _)
  map_comp f g := by
    rw [← F.map_comp]
    apply h
    have eq := congrArg₂ Function.comp (rep_act g).symm (rep_act f).symm
    exact (rep_act _).trans eq

private theorem factor (F : Interface ⥤ D) (h : RespectsMeaning F) :
    forgetCode ⋙ descend F h = F := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro A B f
  exact heq_of_eq (h _ _ (rep_act (forgetCode.map f)))

private theorem map_heq {F G : Interface ⥤ D} (h : F = G) {A B : Interface} (f : A ⟶ B) :
    F.map f ≍ G.map f := by cases h; rfl

private theorem unique {F G : Extensional ⥤ D} (h : forgetCode ⋙ F = forgetCode ⋙ G) : F = G := by
  apply CategoryTheory.Functor.hext (fun X => congrArg (fun k => k.obj X.interface) h)
  intro X Y f
  obtain ⟨_, p, rfl⟩ := f
  exact map_heq h (present p)

public theorem factor_iff (F : Interface ⥤ D) :
    (∃! G : Extensional ⥤ D, forgetCode ⋙ G = F) ↔ RespectsMeaning F := by
  constructor
  · rintro ⟨G, rfl, _⟩ A B f g eq
    have h : forgetCode.map f = forgetCode.map g := Subtype.ext eq
    exact congrArg G.map h
  · intro h
    exact ⟨descend F h, factor F h, fun _ eq => unique (eq.trans (factor F h).symm)⟩

end Silmaril.Calculi.ForspTypedCategory.Proofs
