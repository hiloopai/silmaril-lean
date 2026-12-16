module

import Silmaril.SSA.SimpleProfiles.Nominal.Thms

/-! # Local sorts, invalid retagging and missing provenance -/

namespace Silmaril.SSA.SimpleProfiles.Nominal.Tests

open SQLite.CallsABI.Nominal (Block)

/-! Removing a local-only type leaves the ABI unchanged. -/

private def missingLocal : Schema :=
  { fileSize with spec := { fileSize.spec with types := fileSize.spec.types.erase .i64 } }

example : missingLocal.spec.self = fileSize.spec.self ∧
    missingLocal.spec.WF ∧ ¬ missingLocal.WF := by decide +kernel

example : ¬ ∃ t : missingLocal.spec.Sort, t.val = .i64 := by
  rintro ⟨⟨_, allowed⟩, rfl⟩
  exact (by decide +kernel : .i64 ∉ missingLocal.spec.types) allowed

example : (fileSize.recoverCell? "MemJournal" (.field ["endpoint", "iOffset"])
    .i64 .i64 24).isSome := by decide +kernel

example : (fileSize.recoverCell? "MemJournal" (.field ["endpoint", "iOffset"])
    .i64 .i64 16).isNone := by decide +kernel

-- Both nominal tags are admitted and erase to .ptr. Only FileChunk is the field's pointee.
example : (fileSize.recoverCell? "MemJournal" (.field ["pFirst"])
    (.ptr "FileChunk") .ptr 16).isSome ∧
    (fileSize.recoverCell? "MemJournal" (.field ["pFirst"])
      (.ptr "MemJournal") .ptr 16).isNone := by decide +kernel

-- A pointer-valued field is not an embedded record. Following it requires another load.
example : fileSize.cell? "MemJournal" (.field ["pFirst", "pNext"]) = none := by decide +kernel

example : (fileSize.recoverCell? "FileChunk" (.field ["pNext"])
    (.ptr "FileChunk") .ptr 0).isSome := by decide +kernel

/-! A single live block, with metadata supplied explicitly. -/

private def block : Block := ⟨64, 80⟩

private def object (tag : String) (space := 0) (off := 0) : Origin :=
  ⟨tag, space, ⟨1, off⟩, block, 80⟩

private def table (o : Origin) : Objects where
  live id := if id = 1 then some block else none
  origin _ _ := some o

private def good := table (object "sqlite3_str")
private def empty : Objects := ⟨fun _ => none, fun _ _ => none⟩

example : nChar.live good 64#64 := by decide +kernel
example : nChar.live (table (object "sqlite3_mutex")) 64#64 = false := by decide +kernel
example : nChar.live (table (object "sqlite3_str" 1)) 64#64 = false := by decide +kernel
example : nChar.live (table (object "sqlite3_str" 0 4)) 68#64 = false := by decide +kernel
example : nChar.live (table (object "sqlite3_str" 0 56)) 120#64 = false := by decide +kernel
example : nChar.live { good with live := empty.live } 64#64 = false := by decide +kernel
example : nChar.live good 72#64 = false := by decide +kernel
example : nChar.live good 0#64 = false := by decide +kernel

private def h : Heap := store (fun _ => 0) .i32 88 42#32
private def g : Grants := ⟨[⟨88, 4⟩], []⟩

example : (versionProgram.pureResult ()).bits = 3054001#32 := rfl

-- A null branch does not attempt recovery.
example : (runMemory empty ⟨[], []⟩ (lengthProgram.tree (0#64, ())) h).map Prod.fst =
    some 0#32 := rfl

example : (lengthProgram.memoryResult good g (⟨64#64⟩, ()) h).map (fun z => z.1.bits) =
    some 42#32 := rfl

-- Plain byte permission cannot replace object metadata or vice versa.
example : ((forget (lengthProgram.tree (64#64, ()))).runMem g h).isSome ∧
    (runMemory empty g (lengthProgram.tree (64#64, ())) h).isNone ∧
    (runMemory good ⟨[], []⟩ (lengthProgram.tree (64#64, ())) h).isNone := by decide +kernel

-- Both mutex views can have valid aligned addresses and still disagree on provenance.
private def locks (childId : Nat) : Objects where
  live _ := some block
  origin tag _ :=
    let id := if tag = "sqlite3_mutex" then 1 else childId
    some ⟨tag, 0, ⟨id, 0⟩, block, 80⟩

example : mutex.live (locks 1) 64#64 ∧ mutex.live (locks 2) 64#64 = false := by decide +kernel

example {W E : Type} (m : SQLite.CallsABI.Model W E) (w w' : W) (tr : List E) :
    ¬ runHelpers (fun _ => locks 2) m (enterProgram.tree (64#64, ())) w tr () w' := by
  rw [enter_checked]
  exact fun ok => (by decide +kernel : ¬mutex.live (locks 2) 64#64) ok.1

-- Exact aliases with consistent origins are allowed.
private def aliased : Objects :=
  { good with
    origin := fun tag _ =>
      some (object tag 0 (if tag = "sqlite_int64" then 24 else 0)) }

private def journalGrants : Grants := ⟨[⟨88, 8⟩], [⟨88, 8⟩]⟩

example (heap : Heap) :
    runMemory aliased journalGrants (fileProgram.tree (64#64, 88#64, ())) heap =
      some (0#32, heap) := by
  erw [file_checked _ _ _ _ _ (by decide +kernel) (by decide +kernel), ← fileSize_tree]
  exact fileSize_alias _ _ _ _ (by decide +kernel) (by decide +kernel) rfl

/-! Data-pointee erasure and snapshot validation. -/

open SQLite.CallsABI.Nominal (PtrContext DataPtr)

-- Only the type set is deduplicated. Argument order and multiplicity survive.
example : fileSize.spec.voidPtr.self.sig.params = [.ptr "void", .ptr "void"] ∧
    fileSize.locals.allows .voidPtr (.atom .i64) ∧
    fileSize.locals.allows .voidPtr (.record "FilePoint") ∧
    length.locals.allows .typed .i1 := by decide +kernel

-- A void signature alone cannot force the missing first-member projection.
example : mutex.parent.sort ≠ mutex.child.sort ∧
    voidSort mutex.parent.sort = voidSort mutex.child.sort := by decide +kernel

example : viaVoid enterProgram.term = eraseTerm enterProgram.term := viaVoid_eq _

private def ctx : PtrContext Nat where
  live _ := good.live
  objectAt _ _ tag ext := tag == "sqlite3_str" && ext == strLayout.extent
  readable _ _ _ := true
  writable _ _ _ := false

private def pkt : DataPtr Nat "sqlite3_str" := ⟨64#64, some ⟨1, 0⟩, lengthSpec⟩

example : (lengthPacket ctx pkt.voidPtr g h).map Prod.fst = some 42#32 := by decide +kernel

example : (lengthPacket ctx ⟨0#64, none, lengthSpec⟩ ⟨[], []⟩ h).map Prod.fst = some 0#32 :=
  by decide +kernel

example : (lengthPacket ctx { pkt.voidPtr with origin := none } g h).isNone := by decide +kernel

example : (lengthPacket { ctx with readable := fun _ _ _ => false } pkt.voidPtr g h).isNone :=
  by decide +kernel

example : (lengthPacket ctx
    { pkt.voidPtr with metadata := { lengthSpec with read := false } } g h).isNone :=
  by decide +kernel

example : (lengthPacket ctx ⟨0#64, none, { lengthSpec with nullable := false }⟩ g h).isNone :=
  by decide +kernel

example : nChar.live (table { object "sqlite3_str" with capacity := 8 }) 64#64 = false :=
  by decide +kernel

end Silmaril.SSA.SimpleProfiles.Nominal.Tests
