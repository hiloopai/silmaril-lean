module

public import Silmaril.Compiler.C.CLifting.Signatures
public import Silmaril.SSA.SimpleProfiles.Thms
import Silmaril.Proofs.Compiler.C.CLifting.Copy
import Silmaril.Proofs.Compiler.C.CLifting.Journal
import Silmaril.Proofs.Compiler.C.CLifting.Leaves
import Silmaril.Proofs.Compiler.C.CLifting.Wrapper
import Silmaril.Proofs.Compiler.C.CLifting.Source

/-! # C2 calls and Neel Krishnaswami's typed SSA

Import this header for the shape-based lowering rules and their concrete
SQLite 3.54.1 instances. All fuel bounds admit arbitrary additional fuel. -/

public section
namespace Silmaril.Compiler.C.CLifting
open Cerberus Compile.C.Sem Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI (Model)

variable {P : C2.Prog} {g : Sym}

theorem Constant.sound (c : Constant P g) (k : Nat) (env : C1.Env) :
    C2.callFn P (k+6) g [] env = .ok (.scalar c.lower.value.toInt, env) :=
  Proofs.Compiler.C.CLifting.constant c k env

/-- Independent of the target heap, for clients with an existing scalar read proof. -/
theorem Getter.call (c : Getter P g) (k : Nat) (env : C1.Env) (p : BitVec 64)
    (v : BitVec 32) (null : p = 0#64 → v = 0#32)
    (read : p ≠ 0#64 → C1.load env.mem (.int 4 false) (p.toNat + c.offset) = .ok v.toNat) :
    C2.callFn P (k+10) g [.scalar p.toNat] env = .ok (.scalar v.toInt, env) :=
  Proofs.Compiler.C.CLifting.getter c k env p v null read

theorem Getter.sound (c : Getter P g) (k : Nat) (env : C1.Env) (G : Grants)
    (h : Heap) (p : BitVec 64) (agree : SameField env.mem G h p c.offset) :
    ∃ r : BitVec 32, (c.lower p).runMem G h = some (r, h) ∧
      C2.callFn P (k+10) g [.scalar p.toNat] env = .ok (.scalar r.toInt, env) :=
  Proofs.Compiler.C.CLifting.lowerGetter c k env G h p agree

/-- Factor the entire C2 call through the helper, including errors. -/
theorem LockWrapper.factor (c : LockWrapper P g) (k : Nat) (env : C1.Env) (p : BitVec 64) :
    C2.callFn P (k+14) g [.scalar p.toNat] env =
      discardReply env (C2.callFn P (k+5) c.target [.scalar p.toNat] (active env c.x p)) :=
  Proofs.Compiler.C.CLifting.factor c k env p

theorem LockWrapper.arguments_eq (c : LockWrapper P g) (k : Nat) (env : C1.Env) (p : BitVec 64) :
    c.arguments (k+5) env p = .ok ([.scalar p.toNat], active env c.x p) :=
  Proofs.Compiler.C.CLifting.arguments c k env p

/-- The foreign model, supplied by the client, determines *all* observable effects. -/
theorem LockWrapper.sound {W E : Type} (c : LockWrapper P g) (m : Model W E)
    (env : C1.Env) (p : BitVec 64) (w w' : W) (tr : List E) :
    c.openCall m env p w tr () w' ↔
      MutexAddress p ∧ (enterBody.tree (p, ())).runCalls m w tr () w' := by
  rw [enter_tree]
  exact Proofs.Compiler.C.CLifting.openCall c m env p w w' tr

theorem queryCertificate (q : Query) :
    q.sym.description = .id q.name ∧ ∃ c : Constant q.prog q.sym, c.bits = q.bits :=
  Proofs.Compiler.C.CLifting.queryCertificate q

theorem lengthCertificate : lengthSym.description = .id "sqlite3_str_length" ∧
    ∃ c : Getter lengthProg lengthSym, c.offset = 24 :=
  Proofs.Compiler.C.CLifting.lengthCertificate

theorem enterTypedCertificate : enterSym.description = .id "pthreadMutexEnter" ∧
    ∃ c : LockWrapper mutexProg enterSym, c.target = lockSym ∧ Signatures.lockTypes c :=
  Proofs.Compiler.C.CLifting.enterTypedCertificate

theorem enterCertificate : enterSym.description = .id "pthreadMutexEnter" ∧
    ∃ c : LockWrapper mutexProg enterSym, c.target = lockSym := by
  obtain ⟨name, c, target, _⟩ := enterTypedCertificate
  exact ⟨name, c, target⟩

theorem queryCall (q : Query) (k : Nat) (env : C1.Env) :
    C2.callFn q.prog (k+6) q.sym [] env = .ok (.scalar q.bits.toInt, env) :=
  Proofs.Compiler.C.CLifting.queryCall q k env

theorem versionCall (k : Nat) (env : C1.Env) :
    C2.callFn Query.version.prog (k+6) Query.version.sym [] env =
      .ok (.scalar ((versionBody.tree ()).value : BitVec 32).toInt, env) :=
  queryCall .version k env

theorem lengthCall (k : Nat) (env : C1.Env) (G : Grants) (h : Heap) (p : BitVec 64)
    (agree : SameField env.mem G h p 24) :
    ∃ r : BitVec 32, (lengthBody.tree (p, ())).runMem G h = some (r, h) ∧
      C2.callFn lengthProg (k+10) lengthSym [.scalar p.toNat] env = .ok (.scalar r.toInt, env) := by
  rw [length_tree]
  exact Proofs.Compiler.C.CLifting.lengthCall k env G h p agree

/-- The closed C2 interpreter cannot supply a successful lock response. -/
theorem enterUnsupported (k : Nat) (env : C1.Env) (p : BitVec 64) :
    C2.callFn mutexProg (k+14) enterSym [.scalar p.toNat] env =
      .error (.unsupported "call of the external function pthread_mutex_lock") :=
  Proofs.Compiler.C.CLifting.enterUnsupported k env p

theorem sizeTypedCertificate : sizeSym.description = .id "memjrnlFileSize" ∧
    ∃ c : Copy sizeProg sizeSym, Signatures.sizeTypes c :=
  Proofs.Compiler.C.CLifting.sizeTypedCertificate

theorem sizeCertificate : sizeSym.description = .id "memjrnlFileSize" ∧
    Nonempty (Copy sizeProg sizeSym) := by
  obtain ⟨name, c, _⟩ := sizeTypedCertificate
  exact ⟨name, ⟨c⟩⟩

theorem Copy.sound (c : Copy P g) (k : Nat) (env : C1.Env) (G : Grants)
    (h : Heap) (p out : BitVec 64) (ok : CopyReady env.mem G h p out) :
    let v := load h .i64 (p.toNat + 24)
    (fileSizeBody.tree (p, out, ())).runMem G h = some (0#32, store h .i64 out.toNat v) ∧
      C2.callFn P (k+15) g [.scalar p.toNat, .scalar out.toNat] env =
        .ok (.scalar 0, copyResult env out v) := by
  rw [fileSize_tree]
  exact Proofs.Compiler.C.CLifting.copySound c k env G h p out ok

theorem sizeCall (k : Nat) (env : C1.Env) (G : Grants)
    (h : Heap) (p out : BitVec 64) (ok : CopyReady env.mem G h p out) :
    let v := load h .i64 (p.toNat + 24)
    (fileSizeBody.tree (p, out, ())).runMem G h = some (0#32, store h .i64 out.toNat v) ∧
      C2.callFn sizeProg (k+15) sizeSym [.scalar p.toNat, .scalar out.toNat] env =
        .ok (.scalar 0, copyResult env out v) := by
  obtain ⟨c⟩ := sizeCertificate.2
  exact c.sound k env G h p out ok

namespace Signatures

open Cerberus SSA.SQLite.CallsABI.Nominal

theorem query_matches (q : Query) : Matches (query q) q.ail := by
  cases q <;> exact ⟨by decide +kernel, rfl, rfl⟩

theorem length_matches : Matches length lengthAil := ⟨by decide +kernel, rfl, rfl⟩

theorem size_matches : Matches size sizeAil := ⟨by decide +kernel, rfl, rfl⟩

theorem enter_matches : Matches Examples.enter mutexAil := ⟨by decide +kernel, rfl, rfl⟩

theorem lock_checked : declaration? mutexAil lockSym = some Examples.lock ∧
    check? Examples.enter Examples.lock = some Examples.site :=
  ⟨rfl, (check_spec ..).2 rfl⟩

/-- With a live parent, the C member address, nominal field argument and
ABI-erased call produce exactly the same finite trace and final world. -/
theorem enter_nominal {Id W E : Type} (c : LockWrapper mutexProg enterSym)
    (env : C1.Env) (m : Model W E) (w w' : W) (tr : List E)
    {x : Location Id} {live : Id → Option Block} {block : Block}
    (root : x.within live block Examples.sqliteMutexLayout.extent) :
    c.openCall m env (x.pointer block "sqlite3_mutex").bits w tr () w' ↔
      ((Examples.site.call m ((x.member 0).pointer block "pthread_mutex_t", ())).bind
        (fun _ => .ret ())) w tr () w' := by
  erw [c.sound, Examples.first_field_call]
  exact and_iff_right (Proofs.Compiler.C.CLifting.mutexAddress_of_within root)

end Signatures
end Silmaril.Compiler.C.CLifting
