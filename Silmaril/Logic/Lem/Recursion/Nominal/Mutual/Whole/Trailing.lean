module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed
public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Thms

/-! # Binding the original parameters of a split nominal equation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing
open Core Elaboration Reconstruction.Expression
open Written (Boundary)
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {X : Forms []}
  {e : Surface.Expr} {ps : List Surface.Pattern} {ls : List String} {Γ : Ctx 0 ls.length} {a : Ty 0}
  {t : Tree get ns [] X ls Γ (curry ps e).val a} {I : TypeModel}

/-- A focused path follows just the introduced ordinary binders. This
lets the shared binding laws transfer lowering and evaluation premises. -/
def focus {ps ls Γ a} {t : Tree get ns [] X ls Γ (curry ps e).val a} :
    Boundary get ns X e ps t → Binding.Focus t e.val
  | .done z => ⟨⟨_, _, _, z⟩, .here⟩
  | .lam _ _ b => ⟨(focus b).body, .lam (focus b).under⟩

abbrev inner (b : Boundary get ns X e ps t) := (focus b).body
abbrev bare (b : Boundary get ns X e ps t) := (inner b).tree

def context (b : Boundary get ns X e ps t) : Reconstruction.Whole.Context :=
  ⟨[], (inner b).locals, (inner b).ctx, (inner b).type, X⟩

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
