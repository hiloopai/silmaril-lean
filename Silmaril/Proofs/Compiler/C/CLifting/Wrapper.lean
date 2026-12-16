module

public import Silmaril.Compiler.C.CLifting.Wrapper
import Silmaril.Proofs.Compiler.C.CLifting.Leaves
import Silmaril.SSA.SimpleProfiles.Calls

public section
namespace Silmaril.Proofs.Compiler.C.CLifting

open Silmaril.Cerberus Silmaril.Cerberus.Ail Silmaril.Compile.C Silmaril.Compile.C.Sem
open Silmaril.Compiler.C.CLifting Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI hiding pthreadMutexEnter

variable {P : C2.Prog} {g : Sym}

private theorem disabled {e : TypedExpression} (h : DiscardZero e)
    (k : Nat) (fd : C1.FunDef) (env : C1.Env) :
    C2.evalD P (k+3) fd e env = .ok env := by
  obtain ⟨q, ty, z, cast, literal⟩ := h.node
  simp only [C2.evalD, h.ty, C2.aggOf]
  rw [C2.evalE, cast, h.ty]
  simp only [evalLiteral literal k env (by rfl), literal.ty, Bind.bind, Except.bind]
  rfl

theorem arguments (c : LockWrapper P g) (k : Nat) (env : C1.Env) (p : BitVec 64) :
    c.arguments (k+5) env p = .ok ([.scalar p.toNat], active env c.x p) := by
  obtain ⟨l, t, addr, member, ty⟩ := c.member
  obtain ⟨pt, proto⟩ := c.proto
  have ev : C2.evalE P (k+4) c.fd c.address (active env c.x p) =
      .ok (p.toNat, active env c.x p) := by
    rw [C2.evalE, addr]
    simp only [memberPlace c.arg member, Nat.add_zero, C1.Place.addr, Bind.bind, Except.bind,
      pure, Except.pure]
  simp only [LockWrapper.arguments, proto, Option.getD_some, C2.evalArgs, ty, C2.aggOf,
    ev, convPtr, Bind.bind, Except.bind, pure, Except.pure]

theorem factor (c : LockWrapper P g) (k : Nat) (env : C1.Env) (p : BitVec 64) :
    C2.callFn P (k+14) g [.scalar p.toNat] env =
      discardReply env (C2.callFn P (k+5) c.target [.scalar p.toNat] (active env c.x p)) := by
  obtain ⟨s, u, e, call, f, id, block, noop, hd, expr, direct, ty, decay, ident⟩ := c.block
  cases id with
  | mk annot annots loc node =>
    simp only [Expression.node] at ident
    subst node
    have args := arguments c k env p
    unfold LockWrapper.arguments at args
    have pre : C2.loop P (k+13) c.fd (some c.fd.body) .stop (active env c.x p) =
        C2.loop P (k+9) c.fd (some u) (.seq [] .stop) (active env c.x p) := by
      simp only [C2.loop, C2.step, block, noop, disabled hd, Bind.bind, Except.bind, pure, Except.pure]
    have cont : C2.loop P (k+9) c.fd (some u) (.seq [] .stop) (active env c.x p) =
        (match C2.callFn P (k+5) c.target [.scalar p.toNat] (active env c.x p) with
        | .error err => .error err
        | .ok (.agg _, _) => .error (.unsupported "an aggregate result in a scalar position")
        | .ok (.scalar _, after) => .ok (none, after)) := by
      rw [C2.loop, C2.step, expr]
      simp only [C2.evalD, ty, C2.aggOf]
      simp only [C2.evalE, direct, ty, decay]
      simp only [args, Bind.bind, Except.bind]
      cases hc : C2.callFn P (k+5) c.target [.scalar p.toNat] (active env c.x p) with
      | error err => rfl
      | ok pair =>
        obtain ⟨v, after⟩ := pair
        cases v <;> rfl
    rw [C2.callFn]
    simp only [c.lookup, c.arg.params, c.arg.locals]
    simp [convPtr, c.ret, C2.aggOf]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    unfold active at pre cont ⊢
    rw [pre, cont]
    rcases C2.callFn P (k+5) c.target [.scalar p.toNat] ⟨(∅ : Std.HashMap Nat Int).insert c.x.number p.toNat, ∅, env.mem, env.out⟩ with err | ⟨v, after⟩
    · rfl
    · cases v <;> rfl

theorem openCall {W E : Type} (c : LockWrapper P g) (m : Model W E)
    (env : C1.Env) (p : BitVec 64) (w w' : W) (tr : List E) :
    c.openCall m env p w tr () w' ↔
      MutexAddress p ∧ (pthreadMutexEnter p).runCalls m w tr () w' := by
  unfold LockWrapper.openCall
  rw [arguments c 0 env p]
  rw [enter_effects]
  simp [Site.call, lockSite, BitVec.toNat_inj]
  intro _; rfl

end Silmaril.Proofs.Compiler.C.CLifting
