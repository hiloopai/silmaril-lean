module

public import Silmaril.Compiler.C.CLifting.Defs

/-! An open call in the non-debug pthread wrapper. C2 has no pthread
external. Keep its argument evaluation and continuation, then use the
per-function SSA handler for the finite observations at that boundary. -/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting

open Cerberus Cerberus.Ail Compile.C Compile.C.Sem SSA.SimpleProfiles SSA.SQLite.CallsABI

/-- The disabled assertion is still a C expression statement. -/
structure DiscardZero (e : TypedExpression) : Prop where
  node : ∃ q t z, e.node = .cast q t z ∧ Literal z 0
  ty : typeOf e = .void

/-- A single pointer to a struct, a disabled assertion, then a direct
call on the address of its first member. The foreign reply is an int. -/
structure LockWrapper (P : C2.Prog) (g : Sym) where
  fd : C1.FunDef
  x : Sym
  objectType : Ctype
  target : Sym
  address : TypedExpression
  lookup : P.funcs[g.number]? = some fd
  arg : PointerArg fd x objectType
  ret : fd.ret = .void
  symbol : P.names[target.number]? = some "pthread_mutex_lock"
  proto : ∃ t, P.protos[target.number]? = some [.ptr t]
  member : ∃ l t, address.node = .unary .address l ∧
    Member P x objectType l 0 t ∧ typeOf address = .ptr t
  block : ∃ s u e call f id, fd.body.node = .block [] [s, u] ∧
    s.node = .expr e ∧ DiscardZero e ∧ u.node = .expr call ∧
    call.node = .call f [address] ∧ typeOf call = .int 4 true ∧
    f.node = .functionDecay id ∧ id.node = .ident target

def LockWrapper.arguments {P g} (c : LockWrapper P g) (fuel : Nat) (entry : C1.Env)
    (p : BitVec 64) : Except C0.Stop (List C2.Val × C1.Env) :=
  C2.evalArgs P fuel c.fd ((P.protos[c.target.number]?).getD [])
    [c.address] (active entry c.x p)

/-- What C2 does with the result of the direct call. A void return is
represented internally by scalar zero. The caller's private frame is restored. -/
def discardReply (entry : C1.Env) :
    Except C0.Stop (C2.Val × C1.Env) → Except C0.Stop (C2.Val × C1.Env)
  | .error e => .error e
  | .ok (.agg _, _) => .error (.unsupported "an aggregate result in a scalar position")
  | .ok (.scalar _, after) =>
    .ok (.scalar 0, ⟨entry.regs, entry.frame, { after.mem with sp := entry.mem.sp }, after.out⟩)

/-- Necessary address conditions. Liveness and synchronization belong to the handler. -/
def MutexAddress (p : BitVec 64) : Prop :=
  p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 40 ≤ 2^64

/-- Finite returns at the open call boundary, for an arbitrary world and
trace. The handler receives the address computed by C2. The world describes
externally visible state, excluding the wrapper's private activation. -/
def LockWrapper.openCall {P g W E} (c : LockWrapper P g) (m : Model W E)
    (entry : C1.Env) (p : BitVec 64) : Rel W E Unit := fun before trace _ after =>
  MutexAddress p ∧ ∃ (a : BitVec 64) (reply : BitVec 32),
    c.arguments 5 entry p = .ok ([.scalar a.toNat], active entry c.x p) ∧
    (m pthreadMutexLock).run (a, ()) before trace reply after

end Silmaril.Compiler.C.CLifting
