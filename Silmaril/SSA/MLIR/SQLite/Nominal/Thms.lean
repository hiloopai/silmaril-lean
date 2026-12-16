module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Defs
public import Silmaril.SSA.MLIR.SQLite.Thms
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Examples
import Silmaril.Proofs.SSA.MLIR.SQLite.Nominal.Call

/-! Exact sort checking before the width-based ordered CF lowering. -/

public section
namespace Silmaril.MLIR.SQLite.Nominal

open Silmaril.SSA.SQLite
open CallsABI.Nominal.Examples (enter site lock sqliteMutexLayout mutexLayout first_field)

theorem request_iff (b : CallsABI.Nominal.Body) (scope : Sorts) (callee : CallsABI.Nominal.Decl)
    (xs : MLIR.Pure.Operands (slots scope) (slots callee.sig.params)) :
    (request? b scope callee xs).isSome = true ↔
      CallsABI.Nominal.Admits b callee ∧ (∀ t ∈ scope, t ∈ b.types) ∧
        selected scope xs = callee.sig.params.map some := by
  unfold request?
  split <;> simp_all

/-- Any continuation observes the nominal call followed by its erased reply. -/
theorem Request.emit_calls {b scope Δ W E} (c : Request b scope) (m : CallsABI.Model W E)
    (env : Arith.Env (slots scope))
    (next : Body (Silmaril.SSA.SimpleProfiles.wrappers b.eraseEnv)
      (results c.site.erase.decl.sig.result ++ slots scope) Δ) :
    ((c.emit next).eval env).runCalls m =
      (c.site.call m (c.arguments env)).bind fun r =>
        let reply := CallsABI.Nominal.eraseRet c.site.decl.sig.result r
        (next.eval ((pack c.site.erase.decl.sig.result reply).append env)).runCalls m :=
  Proofs.emit c m env next

theorem Request.calls {b scope W E} (c : Request b scope) (m : CallsABI.Model W E)
    (env : Arith.Env (slots scope)) (k : Nat) (w w' : W) (tr : List E) :
    (run c.discard (k + 1) env).runCalls m w tr (some .nil) w' ↔
      ∃ r, c.site.call m (c.arguments env) w tr r w' :=
  Proofs.calls c m env k w w' tr

/-- Keep both the projected field and the original argument in scope. -/
@[expose] def lockRequest : Request enter [.ptr "pthread_mutex_t", .ptr "sqlite3_mutex"] :=
  ⟨site, .cons .here .nil, by decide +kernel, rfl⟩

/-- Both operand lists have the right widths. Only the field has the right tag. -/
theorem lock_operands :
    let scope := [CallsABI.Nominal.Ty.ptr "pthread_mutex_t", .ptr "sqlite3_mutex"]
    (request? enter scope lock (.cons .here .nil)).isSome = true ∧
      (request? enter scope lock (.cons (.there .here) .nil)).isSome = false :=
  by decide +kernel

/-- The checked projection is physically valid in the same live allocation.
The member and parent have identical address bits at offset zero. -/
theorem lock_projection {Id W E} {x : CallsABI.Nominal.Location Id} {live block}
    (root : x.within live block sqliteMutexLayout.extent)
    (m : CallsABI.Model W E) (w w' : W) (tr : List E) :
    (x.member 0).within live block mutexLayout.extent ∧
      ((run mutexEnter 1 (.cons (x.pointer block "sqlite3_mutex").bits .nil)).runCalls
        m w tr (some .nil) w' ↔
        ∃ r, site.call m ((x.member 0).pointer block "pthread_mutex_t", ()) w tr r w') :=
  ⟨(first_field root).1, lockRequest.calls m
    (.cons ((x.member 0).pointer block "pthread_mutex_t").bits
      (.cons (x.pointer block "sqlite3_mutex").bits .nil)) 0 w w' tr⟩

end Silmaril.MLIR.SQLite.Nominal
