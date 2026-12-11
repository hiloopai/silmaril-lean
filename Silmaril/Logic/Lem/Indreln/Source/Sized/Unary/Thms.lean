module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Unary.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Sized.Unary

/-! # Evaluation of a unary rule over arbitrary earlier models -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Unary
open Core
variable {m : Surface.Relation} {ns : Elaboration.Namespace}
  {w : Elaboration.World} {T : TypeModel} (M : @Model T w.frag)
  (u : Domain ns m) (r : Row m) (D : TypeModel)

/-- Even the false-guard case has the full instance domain. -/
theorem admitted : (family w u r D).Admitted M :=
  fun v δ X Y _ i xs h =>
    (Proofs.step M u r v δ Y i xs).mpr ((Proofs.step M u r v δ X i xs).mp h)

variable (v : u.header.Index) (δ : TyEnv u.params.types.length)

theorem member (xs : Args T (u.header.sig v) δ 0) :
    xs ∈ Indreln.Positive.denotes M δ (group w u r v).clauses (admitted M u r D v δ) 0 ↔ r.test = true := by
  erw [← Indreln.Positive.unfold]
  exact Proofs.step M u r v δ _ 0 xs

theorem value :
    u.header.observe ((family w u r D).model M (admitted M u r D)) v 0 δ = fun _ => r.test := by
  erw [Headers.read]
  exact applyPred_ext fun xs =>
    (Indreln.Positive.model_rel M δ _ (admitted M u r D v) 0 xs).trans (member M u r D v δ xs)

end Silmaril.Logic.Lem.Indreln.Source.Sized.Unary
