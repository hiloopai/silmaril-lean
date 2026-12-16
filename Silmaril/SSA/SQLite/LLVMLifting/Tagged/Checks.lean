module

import Silmaril.SSA.SQLite.LLVMLifting.Tagged.Thms

namespace Silmaril.SSA.SQLite.LLVMLifting.Tagged

open SQLite.CallsABI

private def length := Examples.sqlite3_str_length
private def enter := Examples.pthreadMutexEnter
private def size := Examples.memjrnlFileSize

private def typedLength : Binding length length.emitted (required length) :=
  ⟨rfl, by decide +kernel⟩

-- Erasing a correctly tagged argument does not erase the LLVM align guard.
example : (typedLength.rewrite? ⟨16, 32⟩ ⟨0, 0⟩ (⟨16#64⟩, ())).isSome = true := by
  decide +kernel
example : (typedLength.rewrite? ⟨16, 32⟩ ⟨0, 0⟩ (⟨20#64⟩, ())).isSome = false := by
  decide +kernel

private def wrongGetter : Nominal.Body :=
  let decl := (required length).self
  ⟨[.ptr "sqlite3_backup", .i32], { decl with sig := ⟨[.ptr "sqlite3_backup"], some .i32⟩ }, []⟩

example : wrongGetter.WF ∧ wrongGetter.self.erase = (required length).self.erase ∧
    (check? length length.emitted wrongGetter).isNone := by decide +kernel

example : required enter = Nominal.Examples.enter := by decide +kernel

private def wrongCall : Nominal.Body :=
  { Nominal.Examples.enter with calls := [Nominal.Examples.wrong] }

example : wrongCall.WF ∧ wrongCall.eraseEnv = (required enter).eraseEnv ∧
    (check? enter enter.emitted wrongCall).isNone := by decide +kernel

private def noView : Nominal.Body :=
  { required size with types := [.ptr "sqlite3_file", .ptr "sqlite_int64", .i32, .i64] }

example : noView.WF ∧ (check? size size.emitted noView).isNone := by decide +kernel

-- A proposed form and its rendering may agree with one another while
-- disagreeing with the actual Clang definition at this name.
private def impostor : Fixture :=
  let b := Body.readOrZero ⟨24, .four, 152⟩
  ⟨length.name, b, b.render length.name, rfl⟩

example : ¬ Matches impostor (required length) := by decide +kernel

end Silmaril.SSA.SQLite.LLVMLifting.Tagged
