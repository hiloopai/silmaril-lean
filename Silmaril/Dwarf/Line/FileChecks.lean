module

import Silmaril.Dwarf.Line.Thms

/-! # Independent file and path examples -/

namespace Silmaril.Dwarf.Line.FileChecks

theorem imageRelative :
    (FileKey.mk [99] [100] [110]).resolvePosix [47, 120] = some [47, 120, 47, 99, 47, 100, 47, 110] :=
  by decide +kernel

theorem absoluteDirectory :
    (FileKey.mk [99] [47, 100] [110]).resolvePosix [47, 120] = some [47, 100, 47, 110] :=
  by decide +kernel

theorem absoluteName :
    (FileKey.mk [99] [47, 100] [47, 110]).resolvePosix [47, 120] = some [47, 110] :=
  by decide +kernel

theorem noImage :
    (FileKey.mk [99] [] [98]).resolvePosix [120] = none := by decide +kernel

/-- RFC 1321 appendix A.5. -/
theorem abc : Digest.md5 [97,98,99] =
    [0x90,0x01,0x50,0x98,0x3c,0xd2,0x4f,0xb0,0xd6,0x96,0x3f,0x7d,0x28,0xe1,0x7f,0x72] := by
  decide +kernel

def dwo : Context := {
  endian := .little, v4CompDir := [], v4AddressSize := 8, split := true,
  sections := fun
    | .strOffsets => some ⟨#[12,0,0,0, 5,0,0,0, 0,0,0,0, 2,0,0,0]⟩
    | .str => some ⟨#[46,0,97,0]⟩
    | _ => none }

def splitName (index : Nat) : Option Path :=
  (splitString .little dwo.sections .dwarf32 index).toOption

theorem splitSecond : splitName 1 = some [97] := by decide +kernel
theorem pastOffsets : splitName 2 = none := by decide +kernel

def withOffsets (data : List UInt8) : Bool :=
  let sections := fun id => if id = Wire.Section.strOffsets then some ⟨data.toArray⟩ else dwo.sections id
  (splitString .little sections .dwarf32 0).isOk

theorem twoTables : withOffsets ([8,0,0,0, 5,0,0,0, 0,0,0,0] ++
    [8,0,0,0, 5,0,0,0, 0,0,0,0]) = false := by decide +kernel

theorem shortEntry : withOffsets [7,0,0,0, 5,0,0,0, 0,0,0] = false := by decide +kernel

theorem badStringOffset : withOffsets [8,0,0,0, 5,0,0,0, 4,0,0,0] = false := by decide +kernel

/-- DWO directory has a numeric time, file has a block timestamp, a
size, and vendor content 0x2000 with a signed value. -/
def splitBytes (form : UInt8) (index : List UInt8) : ByteArray :=
  let body : List UInt8 :=
    [1, 1, 1, 0, 1, 1,
     2, 1, 0x25, 3, 0x0f, 1, 0, 42,
     4, 1, form, 3, 9, 4, 0x0b, 0x80, 0x40, 0x0d, 1] ++ index ++ [2, 0, 255, 3, 0x7f]
  ⟨(Wire.encode .little 4 (8 + body.length) ++ [5, 0, 1, 0] ++
    Wire.encode .little 4 body.length ++ body).toArray⟩

def metadata (form : UInt8) (index : List UInt8) : Bool :=
  match decode dwo (.ofBytes (splitBytes form index)) with
  | .error _ => false
  | .ok (t, _) =>
    let dir := t.header.directoryTable.bind (fun ds => ds.entries[0]?)
    let file := t.matrix.files[0]?
    dir == some { name := [46], timestamp := some (.inl 42) } &&
    file == some { name := [97], size := some 3, timestamp := some (.inr [0, 255]),
                   extensions := #[⟨0x2000, 0x0d, .signed (-1)⟩] }

theorem allSplitForms :
    (metadata 0x1a [1] && metadata 0x25 [1] && metadata 0x26 [1,0] &&
      metadata 0x27 [1,0,0] && metadata 0x28 [1,0,0,0]) = true := by decide +kernel

theorem splitDirect :
    (decode dwo (.ofBytes (splitBytes 0x1f [0,0,0,0]))).isOk = false := by decide +kernel

theorem oversizedIndex :
    (decode dwo (.ofBytes (splitBytes 0x27 [1,0,1]))).isOk = false := by decide +kernel

theorem ordinaryIndex :
    (decode { dwo with split := false } (.ofBytes (splitBytes 0x25 [1]))).isOk = false :=
  by decide +kernel

/-- A single v5 CU with a statement list, a primary source and one sequence.
The source is an input to the example, never reconstructed from these bytes. -/
def image (stmt : UInt8) : Image := {
  objectId := 4, endian := .little,
  sections := fun
    | .abbrev => some ⟨#[1,0x11,0, 3,8, 0x1b,8, 0x10,0x17, 0,0, 0]⟩
    | .info => some ⟨#[17,0,0,0, 5,0,1,1, 0,0,0,0, 1,97,0,46,0,stmt,0,0,0]⟩
    | .line => some ⟨#[39,0,0,0, 5,0,1,0,25,0,0,0,
                       1,1,1,0,1,5,0,1,1,1, 1,1,8,1,46,0, 2,1,8,4,11,1,97,0,1,
                       4,0,1,0,1,1]⟩
    | _ => none }

def source : Input := ⟨[47,116,47,97], [10], none⟩
def invocation : Invocation := ⟨[47,116], [47,116], 7⟩

def history : History := {
  emitted := fun x u i => x = image 0 ∧ u = ⟨4, .info, 0⟩ ∧ i = invocation,
  assigned := fun n id => n = 0 ∧ id = 7,
  opened := fun id file => id = 7 ∧ file = source }

def observations : Inputs := {
  invocation,
  assigned := fun n => if n = 0 then some 7 else none,
  opened := fun id => if id = 7 then some source else none }

theorem evidence : Witnessed history (image 0) ((image 0).id 0) observations := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩ <;> simp [observations, history] <;> grind

theorem accepts : (checkUnit (image 0) 0 observations).isOk = true := by decide +kernel

theorem identified : ∃ ut, Linked (image 0) 0 ut ∧ Identified history (image 0) 0 ut invocation := by
  have success := accepts
  cases h : checkUnit (image 0) 0 observations <;> simp [h, Except.isOk, Except.toBool] at success
  exact ⟨_, checkUnit_sound evidence h⟩

theorem interior : (checkUnit (image 1) 0 observations).isOk = false := by decide +kernel

theorem wrongSize :
    (checkUnit (image 0) 0 { observations with opened := fun _ => some { source with bytes := [] } }).isOk =
      false := by decide +kernel

/-- Same name and size, different bytes. This CU carries no checksum. -/
def forged : Inputs :=
  { observations with opened := fun _ => some { source with bytes := [11] } }

theorem inventoryAloneInsufficient : (checkUnit (image 0) 0 forged).isOk = true := by decide +kernel

theorem forgeryHasNoWitness : ¬ Witnessed history (image 0) ((image 0).id 0) forged := by
  intro w
  have eq := (w.opened 7 _ rfl source).mp ⟨rfl, rfl⟩
  exact (by decide +kernel : source ≠ { source with bytes := [11] }) eq

end Silmaril.Dwarf.Line.FileChecks
