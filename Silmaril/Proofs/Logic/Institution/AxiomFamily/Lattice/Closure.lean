module

public import Silmaril.Logic.Institution.AxiomFamily.Lattice.Defs

public section

namespace Silmaril.Proofs.Logic.Institution.AxiomFamily

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Institution.AxiomFamily

universe u v w m n

variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Room.{w, m, n})
  (A B : AxiomFamily I)

theorem institution_eq_of_semanticClosure_eq (h : semanticClosure I A = semanticClosure I B) :
    institution I A = institution I B := by
  let H (C : (semanticClosure I).Closeds) : Sign ⥤ Theory I :=
    ObjectProperty.lift _ (presentation I C.val)
      (fun T => congrArg (fun D : AxiomFamily I => D.obj T) C.property.closure_eq)
  exact congrArg (fun C => H C ⋙ Theory.institution I)
    (Subtype.ext h : (semanticClosure I).toCloseds A = (semanticClosure I).toCloseds B)

theorem isIso_comorphism {A B : AxiomFamily I} (h : A ≤ B)
    (e : ∀ T, IsIso (component I T h)) : IsIso (comorphism I h) := by
  let f : institution I A ⟶ institution I B := (comorphism I h).ρ
  have (T : Sign) : IsIso (f.app T) := e T
  have := NatIso.isIso_of_isIso_app f
  exact ⟨⟨𝟭 Sign, inv f⟩, Inst.CoHom.ext rfl (IsIso.hom_inv_id f),
    Inst.CoHom.ext rfl (IsIso.inv_hom_id f)⟩

end Silmaril.Proofs.Logic.Institution.AxiomFamily
