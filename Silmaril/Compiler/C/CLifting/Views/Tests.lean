module

import Silmaril.Compiler.C.CLifting.Views.Thms
import Silmaril.Compiler.C.CLifting.Tests

/-! Kernel-checked regressions on the actual C types and a synthetic
memory snapshot. The snapshot is an explicit assumption at each use. -/

namespace Silmaril.Compiler.C.CLifting.Views.Tests

open SSA.SimpleProfiles
open SSA.SQLite.CallsABI.Nominal (PtrSpec PtrContext DataPtr reconstruct?)
open SSA.SQLite.CallsABI.Nominal renaming Dialect → LocalDialect

-- The source declaration still matches when the type of the local is removed.
private def missing : LocalDialect :=
  { size with body := { size.body with types := size.body.types.erase (.ptr "MemJournal") } }

example : Signatures.Matches missing.body sizeAil ∧ missing.WF :=
  ⟨⟨by decide +kernel, Signatures.size_matches.2⟩, by decide +kernel⟩

example : ¬ Checked missing sizeAil := by
  intro ok; have h := ok.2.2
  rw [size_types] at h
  contradiction

example : ¬ Checked { length with allowI1 := false } lengthAil := by
  intro ok; have h := ok.2.2
  rw [length_types] at h
  contradiction

-- A forward pointee is allowed, but loading it as a record is forbidden.
-- The recursive chunk link is a pointer and never expands by value.
example : size.allows .typed (.atom (.ptr "sqlite3_io_methods")) ∧
    ¬size.allows .typed (.record "sqlite3_io_methods") ∧
    size.allows .voidPtr (.record "FilePoint") ∧
    Nominal.resolve size.layouts "FileChunk" ["pNext"] = some (0, .scalar (.ptr "FileChunk")) ∧
    enter.allows .voidPtr (.atom (.fnptr "pthread_mutex_lock")) := by decide +kernel

example : ¬layoutOK lengthAil { Nominal.strLayout with fields := [⟨"nChar", 20, .scalar .i32⟩] } :=
  by decide +kernel

-- A file header and an additional effective journal view at the same
-- live location. An initialized read of the field still needs a grant.
private def snapshot (journal : Bool) : PtrContext Nat where
  live space id := if space = 0 ∧ id = 1 then some ⟨4096, 80⟩ else none
  objectAt _ x tag _ :=
    if x.offset == 0 then tag == "sqlite3_file" || (journal && tag == "MemJournal")
    else x.offset == 24 && tag == "sqlite_int64"
  readable _ _ _ := true
  writable _ x n := x.offset == 24 && n == 8

private def file : DataPtr Nat fileSpec.tag := ⟨4096, some ⟨1, 0⟩, fileSpec⟩
private def journal : DataPtr Nat journalSpec.tag := ⟨4096, some ⟨1, 0⟩, journalSpec⟩
private def dest : DataPtr Nat outputSpec.tag := ⟨4120, some ⟨1, 24⟩, outputSpec⟩

private def f : Valid size (snapshot true) fileSpec := ⟨file, by decide +kernel⟩
private def j : Valid Nominal.fileSize.locals (snapshot true) journalSpec := ⟨journal, by decide +kernel⟩
private def y : Valid Nominal.fileSize.locals (snapshot true) outputSpec := ⟨dest, by decide +kernel⟩

example : pair? size Nominal.fileSize.locals (snapshot true) fileSpec journalSpec file.voidPtr journalSpec =
    some (f, j) := (pair_spec ..).mpr ⟨rfl, rfl, rfl⟩

-- The public header remains valid. The cast now fails even with a
-- sufficiently large allocation and exactly the same address bits.
example : file.valid size (snapshot false) fileSpec ∧
    (pair? size Nominal.fileSize.locals (snapshot false) fileSpec journalSpec file.voidPtr journalSpec).isNone :=
  by decide +kernel

example : (pair? size Nominal.fileSize.locals (snapshot true) fileSpec journalSpec
    file.voidPtr { journalSpec with read := false }).isNone := by decide +kernel

example : (reconstruct? Nominal.fileSize.locals (snapshot true) outputSpec
    { dest.voidPtr with metadata := { outputSpec with space := 1 } }).isNone := by decide +kernel

example : (reconstruct? Nominal.fileSize.locals (snapshot true) outputSpec
    { dest.voidPtr with origin := some ⟨2, 24⟩ }).isNone := by decide +kernel

private def heap : Heap := fun _ => 7
private def grants : Grants := ⟨[⟨4120, 8⟩], [⟨4120, 8⟩]⟩

-- The output aliases the input field. Read first and then write.
example : (sizePacket (snapshot true) f.val.voidPtr j.val.metadata y.val.voidPtr grants heap).map
    (fun (r, h) => (r, h 4120)) = some (0#32, 7) := by
  rw [size_eq f j y rfl rfl]; decide +kernel

example : (sizePacket (snapshot true) f.val.voidPtr j.val.metadata y.val.voidPtr ⟨grants.reads, []⟩ heap).isNone := by
  rw [size_eq f j y rfl rfl]; decide +kernel

example : (Nominal.lengthPacket (snapshot false) ⟨0, none, Nominal.lengthSpec⟩ ⟨[], []⟩ heap).isSome ∧
    (Nominal.lengthPacket (snapshot false) ⟨0, some ⟨1, 0⟩, Nominal.lengthSpec⟩ ⟨[], []⟩ heap).isNone :=
  by decide +kernel

-- Misalignment rejects even when the type and write oracles approve.
example : (reconstruct? Nominal.fileSize.locals
    { snapshot true with objectAt := fun _ _ _ _ => true, writable := fun _ _ _ => true }
    outputSpec ⟨4121, some ⟨1, 25⟩, outputSpec⟩).isNone := by decide +kernel

-- No handler can manufacture a return after a failed member check.
private def noLock : PtrContext Nat :=
  { snapshot false with objectAt := fun _ _ tag _ => tag == "sqlite3_mutex" }

private def parent : DataPtr Nat mutexSpec.tag := ⟨4096, some ⟨1, 0⟩, mutexSpec⟩

example : parent.valid Nominal.enter.locals noLock mutexSpec := by decide +kernel

example {W E : Type} (m : SSA.SQLite.CallsABI.Model W E) (w w' : W) (tr : List E) :
    ¬enterPacket (fun _ => noLock) m parent.voidPtr lockSpec w tr () w' := by
  have reject : pair? Nominal.enter.locals Nominal.enter.locals noLock mutexSpec lockSpec
      parent.voidPtr lockSpec = none := by rfl
  simp [enterPacket, reject]

end Silmaril.Compiler.C.CLifting.Views.Tests
