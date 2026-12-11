module

public import Silmaril.Calculi.ForspCBPV.Programs
public import Silmaril.Calculi.ForspCBPV.Thms
import Silmaril.Proofs.Calculi.ForspCBPV.Divergence

/-! Unbounded proofs for the recursion and evaluation-order examples. -/

public section
namespace Silmaril.Calculi.ForspCBPV.Proofs

open Examples
open Ident (user)

theorem loop_diverges (δ : Ops Int64) : Diverges δ .nil loop := by
  let body : Comp Int64 := .force (.var (user "self"))
  let ρ := Env.nil.unfold (user "self") body
  have edge : Demand δ (ρ, body) (ρ, body) := .recur rfl
  exact prepend .fix ⟨fun _ => (ρ, body), rfl, fun _ => edge⟩

theorem ignoreOmega_cbv : CBV.Diverges .nil ignoreOmega := by
  let body : Term Int64 := .app (.var "x") (.var "x")
  let ρ := CBV.Context.bind "x" (.lam "x" body .nil) .nil
  have edge : CBV.Demand (ρ, body) (ρ, body) := .body (.var rfl) (.var rfl)
  exact prepend (.operand .lam) (prepend (.body .lam .lam) ⟨fun _ => (ρ, body), rfl, fun _ => edge⟩)

private def localEnv (count : Nat) (start : Int64) (caller : Env Int64) :=
  Env.bind (user "n") (.lit start) (.bind (user "count") (.thunk (numeral count) caller)
    (Env.nil.unfold (user "self") factorialBody))

private theorem cases_eval (count : Nat) (start : Int64) (caller : Env Int64) :
    Eval arithmetic (localEnv count start caller) casesBody (.ret (.lit (falling count start))) := by
  induction count generalizing caller start with
  | zero => exact .app rfl (.app rfl (.force rfl .lam) .lam) (.force rfl (.ret rfl))
  | succ count ih =>
    refine .app rfl (.app rfl (.force rfl .lam) .lam) (.app rfl (.force rfl .lam) ?_)
    refine .bind (.prim rfl rfl rfl) (.bind ?_ (.prim rfl rfl rfl))
    exact .app rfl (.app rfl (.recur rfl .lam) .lam) (ih _ _)

theorem falling_eval (count : Nat) (start : Int64) :
    Eval arithmetic .nil (fallingProgram count start) (.ret (.lit (falling count start))) :=
  .app rfl (.app rfl (.fix .lam) .lam) (cases_eval count start .nil)

end Silmaril.Calculi.ForspCBPV.Proofs
