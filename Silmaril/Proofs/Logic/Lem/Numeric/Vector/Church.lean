module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Defs
import Silmaril.Logic.Lem.Classes.Passing.Thms
import Silmaril.Logic.Lem.Indreln.Binders.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs
open Core Indreln.Binders
variable {T : TypeModel} {n d : Nat} {Γ : Ctx n d}
  {a : Core.Ty n} {w : Nat} (δ : TyEnv n) (ρ : @Env _ _ T δ Γ)
  (xs : Fin w → @Val _ T δ a)

theorem eval_project (i : Fin w) :
    letI := T
    encode a w δ xs ((project a w i).eval (noGlobals T) δ ρ) = xs i := by
  let _ := T
  unfold encode project
  rw [Classes.eval_abstractArgs]
  exact (eval_rename (noGlobals T) δ (.var i) (inner Γ (items a w)) (extend ρ xs)).trans
    (congrFun (pull_inner δ ρ xs) i)

private theorem selector_ext :
    letI := T
    Function.Injective (Curried.uncurry δ (items a w) a) := by
  let _ := T
  induction w with
  | zero => exact fun _ _ h => congrFun h (fun i => i.elim0)
  | succ w ih =>
      intro f g h
      funext x
      apply ih
      funext ys
      exact congrFun h (Fin.cases x ys)

theorem project_eq (i : Fin w) :
    letI := T
    (project a w i).eval (noGlobals T) δ ρ = Curried.curry δ (items a w) a (fun ys => ys i) := by
  let _ := T
  apply selector_ext δ
  funext ys
  rw [Curried.uncurry_curry]
  exact eval_project δ ρ ys i

theorem eval_literal (ts : Fin w → Term pure Γ a) :
    letI := T
    (literal a w ts).eval (noGlobals T) δ ρ = encode a w δ (fun i => (ts i).eval (noGlobals T) δ ρ) := by
  let _ := T
  funext f
  simp only [literal, Term.eval]
  erw [Term.eval_apps]
  apply congrArg (Curried.uncurry δ (items a w) a f)
  funext i
  exact eval_rename (noGlobals T) δ (ts i) _ (ρ.push (a := selector a w) f)

end Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs
