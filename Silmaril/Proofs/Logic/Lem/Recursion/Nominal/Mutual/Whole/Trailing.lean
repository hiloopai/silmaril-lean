module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing.Proofs
open Core Elaboration Reconstruction.Expression
open Written (Boundary)
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {X : Forms []}
  {e : Surface.Expr} {ps : List Surface.Pattern} {ls : List String} {Γ : Ctx 0 ls.length} {a : Ty 0}
  {t : Tree get ns [] X ls Γ (curry ps e).val a} {I : TypeModel}

theorem result (b : Boundary get ns X e ps t) {n : Nat} (args : Fin n → Ty 0)
    (r : Ty 0) (size : n = ps.length) (shape : a = Ty.arrows args r) :
    (inner b).type = r := by
  induction b generalizing n with
  | done =>
    cases n with
    | zero => exact shape
    | succ => cases size
  | lam _ _ _ ih =>
    cases n with
    | zero => cases size
    | succ k =>
      exact ih (fun j : Fin k => args j.succ) (Nat.succ.inj size) (Ty.arr.inj shape).2

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing.Proofs
