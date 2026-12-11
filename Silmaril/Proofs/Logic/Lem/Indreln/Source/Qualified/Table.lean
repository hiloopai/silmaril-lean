module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Defs
import Silmaril.Logic.Lem.Datatype.Operators.Transport

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Proofs
open Core
variable {T : TypeModel} {w : Elaboration.World} {ns : Elaboration.Namespace}
  {c : Context w} {ms : List Surface.Relation} (b : Headers ns (c.lookup ns) ms)

private theorem cancel {n : Nat} {δ : TyEnv n} {a t : Ty n} (h : a = t) (x y : @Val n T δ a)
    (e : (h ▸ x : Val δ t) = h ▸ y) : x = y := by cases h; exact e

theorem ext {Y Z : @Model T b.fragment} (eq : ∀ v δ ds, b.observe v δ Y ds = b.observe v δ Z ds) : Y = Z := by
  funext s ⟨i, x⟩
  cases x with
  | mk ν ok =>
    funext δ
    apply cancel (b.specializes ⟨ν, ok⟩ i)
    apply (Datatype.uncurried δ (b.inputs ⟨ν, ok⟩).tel.types (predicateTypes (b.sig ⟨ν, ok⟩) i)).injective
    exact funext fun ds => congrFun (eq ⟨ν, ok⟩ δ ds) i

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Proofs
