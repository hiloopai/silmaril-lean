module

public import Silmaril.Formats.Sqlite.Wal.Defs
public import Silmaril.Prelude.CReflect.Typed

/-! Seven source fields and eight big-endian words of the SQLite WAL header. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal.Header

open ScalarABI (CScalar Target)
open CReflect

/-- The decoded model groups the checksum words and permits arbitrary page sizes. -/
instance : StructLike Header where
  fields := .ofFin 7
    ["magic", "version", "pageSize", "checkpointSeq", "salt1", "salt2", "stored"].get
    (fun i => match i.val with | 2 => Nat | 6 => Checksum | _ => UInt32)

/-- Width evidence only. This imposes no admission or checksum policy. -/
structure Checked where
  raw : Header
  fits : raw.pageSize < UInt32.size

def check? (h : Header) : Option Checked :=
  if p : h.pageSize < UInt32.size then some ⟨h, p⟩ else none

inductive Word where
  | magic | version | pageSize | checkpointSeq | salt1 | salt2 | checksum1 | checksum2
  deriving DecidableEq, Repr

def Word.all : List Word :=
  [.magic, .version, .pageSize, .checkpointSeq, .salt1, .salt2, .checksum1, .checksum2]

def Word.position (w : Word) : Fin 8 := ⟨w.ctorIdx, by cases w <;> decide⟩

abbrev Word.slots : Slots where
  count := 8
  Index := Word
  toFin := position
  fromFin := all.get
  from_to w := by cases w <;> rfl
  to_from := by decide +kernel
  name w := ["magic", "version", "pageSize", "checkpointSeq", "salt1", "salt2",
    "checksum1", "checksum2"].get w.position
  type _ := UInt32

def Checked.getField (h : Checked) : Word → UInt32
  | .magic => h.raw.magic
  | .version => h.raw.version
  | .pageSize => UInt32.ofNatLT h.raw.pageSize h.fits
  | .checkpointSeq => h.raw.checkpointSeq
  | .salt1 => h.raw.salt1
  | .salt2 => h.raw.salt2
  | .checksum1 => h.raw.stored.1
  | .checksum2 => h.raw.stored.2

/-- Packed placement makes no alignment assumption about the source file. -/
def Word.record : CLayout.Record CScalar 8 where
  packed := true
  members _ := CLayout.HasType.ty UInt32

instance : StructLike Checked := ⟨Word.slots⟩
instance : CLayout.HasType Checked := ⟨Word.record.ty⟩

instance (abi : Target) : HasBindingIn abi Checked CScalar where
  binding := .record {
    packed := true, members := fun _ => treeIn abi UInt32
    eq := rfl, names := fun _ => trivial }

instance : HasBinding Checked CScalar :=
  HasBindingIn.select Target.x86_64SysV Checked rfl

instance (abi : Target) : CTypeLikeIn abi Checked CScalar where
  providers := fun _ => Provider.explicit (T := UInt32) abi
  agrees := ⟨rfl, fun _ => rfl⟩

instance : CTypeLike Checked CScalar :=
  CTypeLikeIn.select Target.x86_64SysV Checked rfl

end Silmaril.Formats.Sqlite.Wal.Header
