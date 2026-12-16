module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Defs
public import Silmaril.SSA.MLIR.SQLite.Thms
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Thms

public section
namespace Silmaril.MLIR.SQLite.Nominal.Proofs

open Silmaril.SSA.SQLite
open CallsABI.Nominal (eraseArgs eraseRet wrapRet)

private theorem erase_values (ts : Sorts) (env : Arith.Env (slots ts)) :
    eraseArgs ts (values ts env) = args (ts.map CallsABI.Nominal.Ty.erase) env := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases env with
    | cons v vs => exact congrArg (Prod.mk v) (ih vs)

theorem calls {b scope W E} (c : Request b scope) (m : CallsABI.Model W E)
    (env : Arith.Env (slots scope)) (k : Nat) (w w' : W) (tr : List E) :
    (run c.discard (k + 1) env).runCalls m w tr (some .nil) w' ↔
      ∃ r, c.site.call m (c.arguments env) w tr r w' := by
  erw [Request.discard, discard_calls]
  have argEq : eraseArgs c.site.decl.sig.params (c.arguments env) =
      args c.site.erase.decl.sig.params (c.operands.eval env) :=
    erase_values _ _
  simp only [CallsABI.Nominal.Site.call, argEq]
  constructor
  · rintro ⟨r, h⟩
    refine ⟨wrapRet _ r, ?_⟩
    erw [CallsABI.Nominal.erase_wrap]
    exact h
  · rintro ⟨r, h⟩
    exact ⟨_, h⟩

theorem emit {b scope Δ W E} (c : Request b scope) (m : CallsABI.Model W E)
    (env : Arith.Env (slots scope))
    (next : Body (Silmaril.SSA.SimpleProfiles.wrappers b.eraseEnv)
      (results c.site.erase.decl.sig.result ++ slots scope) Δ) :
    ((c.emit next).eval env).runCalls m =
      (c.site.call m (c.arguments env)).bind fun r =>
        let reply := CallsABI.Nominal.eraseRet c.site.decl.sig.result r
        (next.eval ((pack c.site.erase.decl.sig.result reply).append env)).runCalls m := by
  erw [CallsABI.Nominal.erase_bind]
  simp only [Request.arguments, erase_values]
  apply congrArg (c.site.erase.call m (args _ (c.operands.eval env))).bind
  funext r
  erw [CallsABI.Nominal.erase_wrap]
  rfl

end Silmaril.MLIR.SQLite.Nominal.Proofs
