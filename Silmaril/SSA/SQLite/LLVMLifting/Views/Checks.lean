module

import Silmaril.SSA.SQLite.LLVMLifting.Views.Translation

/-! Check both views on pinned Clang definitions with synthetic snapshots. -/

namespace Silmaril.SSA.SQLite.LLVMLifting.Views

open SQLite.CallsABI.Nominal (View DataPtr PtrContext PtrSpec Dialect)
open Examples (sqlite3_str_length pthreadMutexEnter memjrnlFileSize)

private def str := required sqlite3_str_length
private def lengthBinding : Binding sqlite3_str_length sqlite3_str_length.emitted str :=
  ⟨⟨rfl, by decide +kernel⟩, by decide +kernel⟩

private def drop (d : Dialect) (t : CallsABI.Nominal.Ty) : Dialect :=
  { d with body := { d.body with types := d.body.types.erase t } }

-- These meet the nominal prototype and ABI, but cannot type the instructions.
example : [ { str with allowI1 := false }, drop str .i8, drop str .i64, drop str (.ptr "u32") ].all
    (fun d => decide (Tagged.Matches sqlite3_str_length d.body ∧ d.WF ∧
      ¬ Covers sqlite3_str_length d)) = true := by decide +kernel

example : lengthBinding.register .voidPtr (n := 2) (t := .i1) (by decide) =
    ⟨.i1, by decide⟩ := rfl

example : (lengthBinding.register .voidPtr (n := 4) (t := .atom (.ptr "u32")) (by decide)).val =
    .atom (.ptr "void") := rfl

-- A legal field at the wrong offset fails the LLVM layout requirement.
private def moved (off : Nat) : Dialect :=
  { str with layouts := [⟨"sqlite3_str", ⟨32, 8⟩, [⟨"nChar", off, .scalar .i32⟩]⟩] }

example : (moved 20).WF ∧ ¬ Covers sqlite3_str_length (moved 20) ∧ ¬ (moved 23).WF :=
  by decide +kernel

private def enter := required pthreadMutexEnter
private def wrong : Dialect :=
  { enter with body := { enter.body with calls := [CallsABI.Nominal.Examples.wrong] } }

example : wrong.WF ∧ wrong.body.voidPtr = enter.body.voidPtr ∧
    (check? pthreadMutexEnter pthreadMutexEnter.emitted wrong).isNone := by decide +kernel

private def ctx : PtrContext Nat where
  live space id := if space == 0 && id == 7 then some ⟨16, 128⟩ else none
  objectAt _ x tag _ := (tag == "sqlite3_str" && x.offset == 0) || (tag == "u32" && x.offset == 24)
  readable _ x n := x.offset == 24 && n == 4
  writable _ _ _ := false

private def packet (spec : PtrSpec) (off := 0) : DataPtr Nat "void" :=
  ⟨BitVec.ofNat 64 (16 + off), some ⟨7, off⟩, spec⟩

private def strPacket : DataPtr Nat "void" := packet (object "sqlite3_str" ⟨32, 8⟩ true)

private def lengthOK (p : DataPtr Nat "void") (c := ctx) : Bool :=
  (lengthBinding.validate? .voidPtr (⟨p.bits⟩, ()) c ⟨some p, none⟩).isSome

example : lengthOK strPacket := by decide +kernel

-- The null branch is valid with no live object and no read permission.
private def dead : PtrContext Nat := { ctx with live := fun _ _ => none, readable := fun _ _ _ => false }

example : lengthOK { strPacket with bits := 0, origin := none } dead := by decide +kernel

-- Reject stale provenance, the wrong space or tag, mismatched bits and denied reads.
example : !lengthOK strPacket dead := by decide +kernel
example : !lengthOK { strPacket with metadata := { strPacket.metadata with space := 1 } } :=
  by decide +kernel
example : !lengthOK { strPacket with metadata := { strPacket.metadata with tag := "void" } } :=
  by decide +kernel
example : !lengthOK { strPacket with bits := 24 } := by decide +kernel
example : !lengthOK strPacket { ctx with readable := fun _ _ _ => false } := by decide +kernel
example : (lengthBinding.validate? .typed (⟨24#64⟩, ()) ctx ⟨some strPacket, none⟩).isNone :=
  by decide +kernel

private def file := required memjrnlFileSize
private def fileBinding : Binding memjrnlFileSize memjrnlFileSize.emitted file :=
  ⟨⟨rfl, by decide +kernel⟩, by decide +kernel⟩

private def fileCtx : PtrContext Nat := { ctx with
  objectAt := fun _ x tag _ =>
    (x.offset == 0 && (tag == "sqlite3_file" || tag == "MemJournal")) ||
    (x.offset == 24 && (tag == "FilePoint" || tag == "sqlite3_int64" || tag == "sqlite_int64"))
  readable := fun _ x n => x.offset == 24 && n == 8
  writable := fun _ x n => x.offset == 24 && n == 8 }

private def fileOK (c : PtrContext Nat) : Bool :=
  let src := packet (object "sqlite3_file" ⟨8, 8⟩)
  let dst := packet (cell "sqlite_int64" 8 true) 24
  (fileBinding.validate? .typed (⟨src.bits⟩, ⟨dst.bits⟩, ()) c ⟨some src, some dst⟩).isSome

-- Both pointers share one allocation. The write aliases the exact read.
example : fileOK fileCtx := by decide +kernel
example : !fileOK { fileCtx with objectAt := fun _ _ tag _ => tag != "MemJournal" } :=
  by decide +kernel
example : !fileOK { fileCtx with writable := fun _ _ _ => false } := by decide +kernel
example : file.body.voidPtr.self.sig.params = [.ptr "void", .ptr "void"] := by decide +kernel

private def enterBinding : Binding pthreadMutexEnter pthreadMutexEnter.emitted enter :=
  ⟨⟨rfl, by decide +kernel⟩, by decide +kernel⟩

private def mutexCtx : PtrContext Nat := { ctx with
  objectAt := fun _ x tag _ => x.offset == 0 && (tag == "sqlite3_mutex" || tag == "pthread_mutex_t")
  readable := fun _ _ n => n == 40
  writable := fun _ _ n => n == 40 }

private def mutexOK (p : DataPtr Nat "void") (c := mutexCtx) : Bool :=
  (enterBinding.validate? .voidPtr (⟨p.bits⟩, ()) c ⟨some p, none⟩).isSome

private def mutexPacket := packet (object "sqlite3_mutex" ⟨40, 8⟩)

example : mutexOK mutexPacket := by decide +kernel
example : !mutexOK { mutexPacket with bits := 0, origin := none } := by decide +kernel
example : !mutexOK mutexPacket { mutexCtx with objectAt := fun _ _ tag _ => tag == "sqlite3_mutex" } :=
  by decide +kernel


-- Check that every dialect admits at least one invocation. Here a
-- synthetic block permits all listed views. The preceding cases use
-- restrictive snapshots and exercise the rejection conditions.
private def sample (name : String) : (b : Body) → (Tagged.prototype name b).Args
  | .constant .. => ()
  | .roundup => (⟨17#32⟩, ())
  | .read .. | .readOrZero _ | .discard _ => (⟨16#64⟩, ())
  | .copySize | .clear .second => (⟨16#64⟩, ⟨40#64⟩, ())
  | .clear .fourth => (⟨0#64⟩, ⟨0#64⟩, ⟨0#32⟩, ⟨40#64⟩, ())

private def sampleCtx : PtrContext Nat := { ctx with
  objectAt := fun _ _ _ _ => true, readable := fun _ _ _ => true, writable := fun _ _ _ => true }

private def runs (f : Fixture) : Bool :=
  match check? f f.emitted (required f) with
  | none => false
  | some r =>
    let args := sample f.name f.body
    let a := accesses f.name f.body (r.args .typed args)
    let make := fun (req : Access) => packet req.spec (req.bits.toNat - 16)
    let ps := ⟨a.1.map make, a.2.map make⟩
    (r.validate? .typed args sampleCtx ps).isSome &&
      (r.validate? .voidPtr (projectArgs _ args) sampleCtx ps).isSome

example : Examples.catalog.all runs = true := by decide +kernel

private def roundup := Examples.sqlite3MemRoundup
private def mask : Binding roundup roundup.emitted (required roundup) :=
  ⟨⟨rfl, by decide +kernel⟩, by decide +kernel⟩

example : (mask.translate? .typed).isSome ∧
    (mask.validate? .typed (⟨0x7ffffff8#32⟩, ()) dead {}).isSome ∧
    (mask.validate? .voidPtr (⟨0x7ffffff9#32⟩, ()) dead {}).isNone := by decide +kernel

end Silmaril.SSA.SQLite.LLVMLifting.Views
