module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
open Typed CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v u' v'
variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
  {i o : Shape T} {ws : Code A N P} {d : Dictionary A N P}
  {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributiveTensor C] {L : Layout T C}
  (M : Model S L) (b : Bodies S sig d) {R U : C}

theorem row_comp (halt : L.obj o ⟶ R) (jump : ∀ q : Point S sig o, Entry L q ⟶ R)
    (q : Point S sig o) (k : R ⟶ U) :
    row M b halt jump q ≫ k = row M b (halt ≫ k) (fun p => jump p ≫ k) q := by
  obtain ⟨i, j, ws, f, ks⟩ := q
  cases f with
  | nil => cases ks <;> rfl
  | cons w f =>
    cases w with
    | lit a => exact Category.assoc _ _ _
    | prim h => exact Category.assoc _ _ _
    | call h => rfl
    | branch h l r =>
      change (M.route h _ ≫ coprod.desc _ _) ≫ k = _
      rw [Category.assoc, coprod.desc_comp]
      rfl

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
