module

import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms
import all Init.Data.Repr

/-! Admission and execution regressions on the Clang fixtures. -/

namespace Silmaril.SSA.SQLite.LLVMLifting.Examples

open SimpleProfiles (Heap Grants Span)

private def object : Span := ⟨16, 32⟩
private def empty : Span := ⟨0, 0⟩
private def rw : Grants := ⟨[object], [object]⟩
private def heap : Heap := fun i => if i = 41 then 2 else 0

/-- One event and a state change are mandatory on each returning call. -/
private def effects : CallsABI.Model Nat Nat :=
  fun _ => ⟨fun _ w => w ≠ 0, fun _ w tr _ w' => tr = [w] ∧ w' = w + 1⟩

example : sqlite3_libversion_number.accepts
    "define noundef i32 @sqlite3_libversion_number() #3 {\n  ret i32 poison\n}\n" = false := by
  decide +kernel

example : sqlite3_libversion_number.accepts
    "define noundef i32 @sqlite3_libversion_number() #3 {\n  ret i32 undef\n}\n" = false := by
  decide +kernel

example : sqlite3_str_length.accepts
    ((Body.readOrZero ⟨28, .eight, 152⟩).render sqlite3_str_length.name) = false := by
  decide +kernel

example : sqlite3_str_length.accepts
    ((Body.readOrZero ⟨24, .four, 152⟩).render sqlite3_str_length.name) = false := by
  decide +kernel

-- Unsigned wrap is possible on the signed-defined path. The signed limit
-- itself produces poison; an unguarded modular answer there is spurious.
example : add? true false 255#8 1 = some 0#8 := by decide +kernel
example : add? false true 255#8 1 = none := by decide +kernel
example : roundup? 17 = some 24 := by decide +kernel
example : roundup? 0x7ffffff8 = some 0x7ffffff8 := by decide +kernel
example : roundup? 0x7ffffff9 = none := by decide +kernel
example : (sqlite3MemRoundup.validate? sqlite3MemRoundup.emitted [] empty empty
    (0x7ffffff9#32, ())).isSome = false := by decide +kernel

-- The null edge needs no permissions. The other edge reads little endian.
example : sqlite3_str_length.body.eval empty empty ⟨[], []⟩ heap effects (0#64, ()) =
    some (0#32, heap) := rfl

example : (sqlite3_str_length.validate? sqlite3_str_length.emitted [] object empty
    (16#64, ())).isSome = true := by decide +kernel

example : sqlite3_str_length.body.eval object empty rw heap effects (16#64, ()) =
    some (512#32, heap) := rfl

example : sqlite3_str_length.body.eval object empty ⟨[], []⟩ heap effects (16#64, ()) =
    none := rfl

-- Address 44 fits four bytes but violates align 8. A one-past GEP is
-- defined but cannot be dereferenced. The last GEP wraps in 64 bits.
example : (sqlite3_str_length.validate? sqlite3_str_length.emitted [] object empty
    (20#64, ())).isSome = false := by decide +kernel
example : gep? object 16 32 = some 48 := by decide +kernel
example : load? object rw heap .i32 16 32 .eight = none := rfl
example : gep? ⟨2^64 - 8, 8⟩ 0xfffffffffffffff8 8 = none := by decide +kernel

-- Copy before store. Alias to the field is permitted; the store still
-- requires its own write grant even when the bytes would be unchanged.
private def copied (out : BitVec 64) (g : Grants) : Option (BitVec 32 × Heap) :=
  memjrnlFileSize.body.eval object object g heap effects (16#64, out, ())

example : (copied 16 rw).map (fun v => (v.1, v.2 17, v.2 41)) = some (0#32, 2, 2) := rfl
example : (copied 40 rw).map (fun v => (v.1, v.2 41)) = some (0#32, 2) := rfl
example : copied 40 ⟨[object], []⟩ = none := rfl
example : copied 36 rw = none := rfl

private def enterOK (env : CallsABI.Env) : Bool :=
  (pthreadMutexEnter.validate? pthreadMutexEnter.emitted env empty empty (16#64, ())).isSome

example : enterOK [CallsABI.pthreadMutexLock] = true := by decide +kernel
example : enterOK [] = false := by decide +kernel
example : enterOK [Mutex.unlock.decl] = false := by decide +kernel
example : enterOK [{CallsABI.pthreadMutexLock with sig := ⟨[.i64], some .i32⟩}] = false := by
  decide +kernel
example : enterOK [{CallsABI.pthreadMutexLock with abi := .linux64}] = false := by decide +kernel

private def enter : CallsABI.Rel Nat Nat Unit :=
  pthreadMutexEnter.body.eval empty empty rw heap effects (16#64, ())

example : enter 4 [4] () 5 := ⟨13#32, show 4 ≠ 0 by decide, rfl, rfl⟩
example : ¬ enter 4 [] () 4 := by rintro ⟨_, _, event, _⟩; cases event
example : ¬ enter 0 [0] () 1 := by rintro ⟨_, pre, _⟩; exact pre rfl

end Silmaril.SSA.SQLite.LLVMLifting.Examples
