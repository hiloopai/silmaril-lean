module

import Silmaril.Compiler.C.CLifting.Validate
meta import Silmaril.Compiler.C.CLifting.Validate
import Silmaril.Compiler.C.CLifting.Bridge.Thms

/-! # C source, ABI and memory boundaries -/

namespace Silmaril.Compiler.C.CLifting.Tests
open Compile.C.Sem SSA.SimpleProfiles
open SSA.SQLite.CallsABI.Nominal.Examples (wrong lock enter)

-- Substituting the parent for its first member passes an ABI-only test.
-- The actual declaration and the nominal checker both reject it.
example : wrong.erase = lock.erase ∧ Signatures.declaration? mutexAil lockSym ≠ some wrong ∧
    (SSA.SQLite.CallsABI.Nominal.check? enter wrong).isNone := by
  rw [Signatures.lock_checked.1]
  decide +kernel

-- This false source claim would read the wrong object at the same address.
example : Signatures.declaration? sizeAil sizeSym ≠
    some { Signatures.size.self with sig := ⟨[.ptr "MemJournal", .ptr "sqlite_int64"], some .i32⟩ } := by
  change Signatures.declaration? sizeAil (entry sizeAil) ≠ _
  rw [Signatures.size_matches.2.1]
  decide +kernel

example (k : Nat) (env : C1.Env) :
    C2.callFn Query.version.prog (k+6) Query.version.sym [] env ≠ .ok (.scalar 3054000, env) := by
  rw [queryCall]
  intro e
  exact (by decide +kernel : (3054001 : Int) ≠ 3054000) (C2.Val.scalar.inj (congrArg Prod.fst (Except.ok.inj e)))

private def rw : Grants := ⟨[⟨4120, 8⟩], [⟨4120, 8⟩]⟩
private def heap : Heap := fun _ => 255
private def sample (initialized : UInt8) : C1.Env :=
  { mem := { bytes := ⟨Array.replicate 80 255⟩, init := ⟨Array.replicate 80 initialized⟩,
             sp := 4176 } }

example : (length? {} ⟨[], []⟩ heap ⟨0#64⟩).isSome := by decide +kernel
example : (length? (sample 1) ⟨[], []⟩ heap ⟨4096#64⟩).isNone := by decide +kernel

-- Uninitialized bytes and a mismatched observation invalidate the rewrite.
#guard (length? (sample 0) rw heap ⟨4096#64⟩).isNone
#guard (length? (sample 1) rw (fun _ => 0) ⟨4096#64⟩).isNone

#guard match C2.callFn lengthProg 10 lengthSym [.scalar 4096] (sample 0) with
  | .error (.undefined _) => true
  | _ => false

-- The signed int return preserves the high bit of the unsigned field.
#guard (length? (sample 1) rw heap ⟨4096#64⟩).bind
    (fun t => (t.val.runMem rw heap).map (fun r => r.1.toInt)) == some (-1)

#guard (C2.callFn lengthProg 10 lengthSym [.scalar 4096] (sample 1)).toOption.map
    (fun r => r.1.int) == some (-1)

-- The out-parameter may point to the field itself but needs a write grant.
#guard (size? (sample 1) rw heap ⟨4096#64⟩ ⟨4120#64⟩).isSome
#guard (size? (sample 1) ⟨rw.reads, []⟩ heap ⟨4096#64⟩ ⟨4120#64⟩).isNone
#guard (size? { mem := { (sample 1).mem with roTop := 4128 } } rw heap
    ⟨4096#64⟩ ⟨4120#64⟩).isNone

-- The LLVM load requires the alignment actually emitted by Clang.
example : ¬ SSA.SQLite.LLVMLifting.Ready ⟨4096, 80⟩ .i32 4100#64 24 .eight := by decide +kernel
example : ¬ MutexAddress 0#64 := fun h => h.1 rfl

end Silmaril.Compiler.C.CLifting.Tests
