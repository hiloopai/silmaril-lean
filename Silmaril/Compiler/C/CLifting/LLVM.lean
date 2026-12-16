module

public import Silmaril.Compiler.C.CLifting.Thms
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms

/-! # C2 and Clang IR over the same typed SSA observations

The C return interprets the 32 result bits as signed. Memory premises relate
only bytes actually read. LLVM additionally requires a live in-bounds
object and the emitted alignment on the executed path. -/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting

open Compile.C.Sem SSA.SimpleProfiles SSA.SQLite
open CallsABI (Model)
open CallsABI.Nominal (Val)

def Query.llvm : Query → LLVMLifting.Fixture
  | .version => LLVMLifting.Examples.sqlite3_libversion_number
  | .threadsafe => LLVMLifting.Examples.sqlite3_threadsafe
  | .keywordCount => LLVMLifting.Examples.sqlite3_keyword_count
  | .globalRecover => LLVMLifting.Examples.sqlite3_global_recover
  | .noopInit => LLVMLifting.Examples.noopMutexInit
  | .noopEnd => LLVMLifting.Examples.noopMutexEnd
  | .pthreadInit => LLVMLifting.Examples.pthreadMutexInit
  | .pthreadEnd => LLVMLifting.Examples.pthreadMutexEnd

variable {W E : Type} (src dst : Span) (G : Grants) (h : Heap) (m : Model W E)

/-- Identify the emitted body before evaluating it at its dependent argument type. -/
theorem queryLLVM (q : Query) (k : Nat) (env : C1.Env) :
    q.llvm.name = q.name ∧ q.llvm.body.sig = (Signatures.query q).self.sig.erase ∧
    ∃ l, q.llvm.body = .constant l q.bits ∧
      (LLVMLifting.Body.constant l q.bits).eval src dst G h m () = some q.bits ∧
      C2.callFn q.prog (k+6) q.sym [] env = .ok (.scalar q.bits.toInt, env) := by
  have c := queryCall q k env
  cases q <;> exact ⟨rfl, rfl, _, rfl, rfl, c⟩

theorem signaturesLLVM :
    Signatures.length.self.sig.erase = LLVMLifting.Examples.sqlite3_str_length.body.sig ∧
    Signatures.size.self.sig.erase = LLVMLifting.Examples.memjrnlFileSize.body.sig ∧
    CallsABI.Nominal.Examples.enter.self.sig.erase = LLVMLifting.Examples.pthreadMutexEnter.body.sig ∧
    CallsABI.Nominal.Examples.enter.eraseEnv = LLVMLifting.Examples.permittedCalls "pthreadMutexEnter" :=
  ⟨rfl, rfl, rfl, by decide +kernel⟩

theorem lengthLLVM (k : Nat) (env : C1.Env) (p : Val (.ptr "sqlite3_str"))
    (agree : SameField env.mem G h p.bits 24)
    (safe : p.bits ≠ 0#64 → LLVMLifting.Ready src .i32 p.bits 24 .eight) :
    ∃ r : BitVec 32,
      LLVMLifting.Examples.sqlite3_str_length.body.eval src dst G h m (p.bits, ()) = some (r, h) ∧
      C2.callFn lengthProg (k+10) lengthSym [.scalar p.bits.toNat] env = .ok (.scalar r.toInt, env) := by
  rw [LLVMLifting.Examples.length_eval src dst G h m p.bits safe, ← length_tree p.bits]
  exact lengthCall k env G h p.bits agree

theorem sizeLLVM (k : Nat) (env : C1.Env) (p : Val (.ptr "sqlite3_file"))
    (out : Val (.ptr "sqlite_int64")) (ok : CopyReady env.mem G h p.bits out.bits)
    (rd : LLVMLifting.Ready src .i64 p.bits 24 .eight)
    (wr : LLVMLifting.Ready dst .i64 out.bits 0 .eight) :
    let v := load h .i64 (p.bits.toNat + 24)
    LLVMLifting.Examples.memjrnlFileSize.body.eval src dst G h m (p.bits, out.bits, ()) =
        some (0#32, store h .i64 out.bits.toNat v) ∧
      C2.callFn sizeProg (k+15) sizeSym [.scalar p.bits.toNat, .scalar out.bits.toNat] env =
        .ok (.scalar 0, copyResult env out.bits v) := by
  rw [LLVMLifting.Examples.fileSize_eval src dst G h m p.bits out.bits rd wr]
  exact sizeCall k env G h p.bits out.bits ok

/-- Equality of finite observations with the same external handler. -/
theorem enterLLVM (c : LockWrapper mutexProg enterSym) (env : C1.Env)
    (p : Val (.ptr "sqlite3_mutex")) (w w' : W) (tr : List E) :
    c.openCall m env p.bits w tr () w' ↔ MutexAddress p.bits ∧
      LLVMLifting.Examples.pthreadMutexEnter.body.eval src dst G h m (p.bits, ()) w tr () w' := by
  rw [LLVMLifting.Examples.enter_eval src dst G h m p.bits]
  exact c.sound m env p.bits w w' tr

end Silmaril.Compiler.C.CLifting
