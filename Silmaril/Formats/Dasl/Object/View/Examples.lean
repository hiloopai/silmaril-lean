module

import Silmaril.Formats.Dasl.Object.View.Thms

/-! Checked examples for the object view: which trees it relates, and transport of
its PER along an injection, a composite renaming and erasure. -/

namespace Silmaril.Formats.Dasl.NamedObject.ViewExamples

open CategoryTheory Silmaril.Formats.Parser

/-- An object named `0` whose target is an object named `1` over `null`. -/
def nested : Named (Fin 2) := .obj 0 (.obj 1 .null)

/-- The same tree with the inner name changed. -/
def renamedInside : Named (Fin 2) := .obj 0 (.obj 0 .null)

/-- An object-rooted tree is related to itself. -/
example : ParseAST.per (view (Fin 2)) nested nested :=
  per_view_iff.mpr ⟨rfl, .obj 0 (.obj 1 .null), rfl⟩

/-- Inline data is not in the view's domain. -/
example : ¬ ParseAST.per (view (Fin 2)) (.list 0 Fin.elim0) (.list 0 Fin.elim0) := by
  rw [per_view_iff, mem_domain_view]
  rintro ⟨_, object, h⟩
  cases object <;> cases h

/-- The view observes nested names. -/
example : ¬ ParseAST.per (view (Fin 2)) nested renamedInside := by
  rw [per_view_iff]; rintro ⟨h, -⟩; cases h

/-- The erased view does not. -/
example : ParseAST.per (erasedView (Fin 2)) nested renamedInside :=
  per_erasedView_iff.mpr ⟨rfl, .obj (.obj .null), rfl⟩

/-- Transport along the composite square of `Fin 2 → Fin 3 → Fin 4`. -/
example : ParseAST.per (view (Fin 4)) (nested.rename (Fin.succ ∘ Fin.castSucc))
    (nested.rename (Fin.succ ∘ Fin.castSucc)) := by
  have h := ParseAST.Hom.per_map (renameSquare Fin.castSucc ≫ renameSquare (Fin.succ : Fin 3 → Fin 4))
    (per_view_iff.mpr ⟨rfl, .obj 0 (.obj 1 .null), rfl⟩ : ParseAST.per (view (Fin 2)) nested nested)
  rwa [renameSquare_comp] at h

example : nested.rename (Fin.succ ∘ Fin.castSucc : Fin 2 → Fin 4) = .obj 1 (.obj 2 .null) := rfl

/-- Erasure after renaming is erasure. -/
example : renameSquare (Fin.castSucc : Fin 2 → Fin 3) ≫ eraseSquare (Fin 3) = eraseSquare (Fin 2) :=
  renameSquare_comp_eraseSquare _

/-- Erasure transports the view PER. -/
example : ParseAST.per ValueObject.view nested.erase nested.erase :=
  per_view_erase (per_view_iff.mpr ⟨rfl, .obj 0 (.obj 1 .null), rfl⟩)

end Silmaril.Formats.Dasl.NamedObject.ViewExamples
