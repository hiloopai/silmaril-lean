module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed

/-! # Binding the original parameters of a split nominal equation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing
open Core Elaboration Reconstruction.Expression
open Written (Boundary)
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {X : Forms []}
  {e : Surface.Expr} {ps : List Surface.Pattern} {ls : List String} {Γ : Ctx 0 ls.length} {a : Ty 0}
  {t : Tree get ns [] X ls Γ (curry ps e).val a} {I : TypeModel}

/-- The locals and type immediately inside the introduced lambdas. -/
structure Inner where
  locals : List String
  ctx : Ctx 0 locals.length
  type : Ty 0

def inner {ps ls Γ a} {t : Tree get ns [] X ls Γ (curry ps e).val a} : Boundary get ns X e ps t → Inner
  | .done _ => ⟨ls, Γ, a⟩
  | .lam _ _ b => inner b

def context (b : Boundary get ns X e ps t) : Reconstruction.Whole.Context :=
  ⟨[], (inner b).locals, (inner b).ctx, (inner b).type, X⟩

def bare {ps ls Γ a} {t : Tree get ns [] X ls Γ (curry ps e).val a} : (b : Boundary get ns X e ps t) →
    Tree get ns [] X (inner b).locals (inner b).ctx e.val (inner b).type
  | .done z => z
  | .lam _ _ b => bare b

/-- Bind exactly the remaining parameters in written order. Works for
any interpretation of the body in the extended scope. -/
def close (δ : TyEnv 0) {ps ls Γ a} {t : Tree get ns [] X ls Γ (curry ps e).val a} : (b : Boundary get ns X e ps t) →
    (@Env _ _ I δ (inner b).ctx → Val δ (inner b).type) → Env δ Γ → Val δ a
  | .done _, v => v
  | .lam _ _ b, v => fun ρ x => close δ b v (ρ.push x)

theorem evaluate (b : Boundary get ns X e ps t) (M : @Model I F) (δ : TyEnv 0) (H : Handler X (Site.Value δ)) :
    close δ b ((bare b).denote (ps := []) M δ H) = t.denote (ps := []) M δ H := by
  induction b with
  | done => rfl
  | lam _ _ b ih => exact funext fun ρ => funext fun x => congrFun ih (ρ.push x)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing
