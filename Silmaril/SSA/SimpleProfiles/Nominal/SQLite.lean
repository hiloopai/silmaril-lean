module

public import Silmaril.SSA.SimpleProfiles.Nominal.Execution
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Examples

/-! # Nominal specializations of four SQLite 3.54.1 functions

All four use Neel Krishnaswami's λ_iter. The selected field descriptions
omit unused members. The journal body starts after the file downcast.
-/

@[expose] public section
namespace Silmaril.SSA.SimpleProfiles.Nominal

open SQLite.CallsABI.Nominal (Record)
open SQLite.CallsABI.Nominal.Examples (journal chunk sqliteMutexLayout mutexLayout)

def i32 (s : Schema) (h : .i32 ∈ s.spec.types) : Integer s :=
  ⟨⟨.i32, h⟩, rfl, by change SQLite.CallsABI.Ty.i32 ≠ .ptr; decide⟩

def version : Schema where
  spec := ⟨[.i32], ⟨.local "sqlite3_libversion_number", .sysv64, ⟨[], some .i32⟩⟩, []⟩
  records := []
  aliases := []

def versionProgram : Program version .pure .pure where
  checked := by decide +kernel
  term := .pop (S := version.typed .pure) (Pure.lit (i32 version (by decide)) 3054001#32) .unit
  finite := by simp [acyclic]

def strLayout : Record := ⟨"sqlite3_str", ⟨32, 8⟩, [⟨"nChar", 24, .scalar .i32⟩]⟩

def length : Schema where
  spec := ⟨[.ptr "sqlite3_str", .i32],
    ⟨.local "sqlite3_str_length", .sysv64, ⟨[.ptr "sqlite3_str"], some .i32⟩⟩, []⟩
  records := [strLayout]
  aliases := []

def nChar : Cell length where
  ptr := ⟨"sqlite3_str", by decide⟩
  place := .field ["nChar"]
  extent := strLayout.extent
  off := 24
  value := ⟨.i32, by decide⟩
  layout := by decide +kernel

def lengthProgram : Program length .mem .imp where
  checked := by decide +kernel
  term := .letpair (.var .z)
    (.case (.pop (S := length.typed .mem) (Pure.isNull nChar.ptr) (.var (.s .z)))
      (.pop (S := length.typed .mem) (Pure.lit (i32 length (by decide)) 0#32) .unit)
      (.eop (S := length.typed .mem) (Op.read nChar) (.pair (.var (.s (.s .z))) .unit)))
  finite := by simp [acyclic]

def filePoint : Record := ⟨"FilePoint", ⟨16, 8⟩,
  [⟨"iOffset", 0, .scalar .i64⟩, ⟨"pChunk", 8, .scalar (.ptr "FileChunk")⟩]⟩

def fileSize : Schema where
  spec := ⟨[.ptr "MemJournal", .ptr "sqlite_int64", .ptr "FileChunk", .i64, .i32],
    ⟨.local "memjrnlFileSize", .sysv64, ⟨[.ptr "MemJournal", .ptr "sqlite_int64"], some .i32⟩⟩,
    []⟩
  records := [{ journal with fields := journal.fields ++ [⟨"endpoint", 24, .embedded "FilePoint"⟩] },
    filePoint, chunk]
  aliases := [("sqlite_int64", .i64)]

def endpoint : Cell fileSize where
  ptr := ⟨"MemJournal", by decide⟩
  place := .field ["endpoint", "iOffset"]
  extent := journal.extent
  off := 24
  value := ⟨.i64, by decide⟩
  layout := by decide +kernel

def sizeOut : Cell fileSize where
  ptr := ⟨"sqlite_int64", by decide⟩
  place := .element 0
  extent := ⟨8, 8⟩
  off := 0
  value := ⟨.i64, by decide⟩
  layout := by decide +kernel

/-- The local i64 appears in neither the parameters nor the result. -/
def fileProgram : Program fileSize .mem .imp where
  checked := by decide +kernel
  term := .letpair (.var .z) (.letpair (.var .z)
    (.let_ (.eop (S := fileSize.typed .mem) (Op.read endpoint)
        (.pair (.var (.s (.s (.s .z)))) .unit))
      (.let_ (.eop (S := fileSize.typed .mem) (Op.write sizeOut)
          (.pair (.var (.s (.s .z))) (.pair (.var .z) .unit)))
        (.pop (S := fileSize.typed .mem) (Pure.lit (i32 fileSize (by decide)) 0#32) .unit))))
  finite := by simp [acyclic]

def enter : Schema :=
  ⟨SQLite.CallsABI.Nominal.Examples.enter, [sqliteMutexLayout, mutexLayout], []⟩

def mutex : First enter where
  parent := ⟨"sqlite3_mutex", by decide⟩
  child := ⟨"pthread_mutex_t", by decide⟩
  field := "mutex"
  outer := sqliteMutexLayout.extent
  inner := mutexLayout.extent
  layout := by decide +kernel
  parentSize := by decide +kernel
  childSize := by decide +kernel
  fits := SQLite.CallsABI.Nominal.Examples.mutex_layout.2

def enterProgram : Program enter .calls .imp where
  checked := by decide +kernel
  term := .let_ (.eop (S := enter.typed .calls) (Op.first mutex) (.var .z))
    (.let_ (.eop (S := enter.typed .calls) (Op.invoke SQLite.CallsABI.Nominal.Examples.site)
      (.pair (.var .z) .unit)) .unit)
  finite := by simp [acyclic]

end Silmaril.SSA.SimpleProfiles.Nominal
