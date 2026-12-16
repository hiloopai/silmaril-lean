module

public import Silmaril.Dwarf.Info.Tree

/-! # Independent wire image for a unit header (DWARF 4/5 §7.5.1) -/

@[expose] public section
namespace Silmaril.Dwarf.Info

def Kind.number : Kind → Nat
  | .compile => 1
  | .typeUnit .. => 2
  | .partialUnit => 3
  | .skeleton _ => 4
  | .splitCompile _ => 5
  | .splitType .. => 6

/-- DWARF 4 partial units share the compilation unit header layout. -/
def Header.infer (h : Header) (tag : Nat) : Header :=
  if h.version == .v4 && h.kind == .compile && tag == 0x3c then
    { h with kind := .partialUnit } else h

/-- Length from the end of the initial length field, in bytes. -/
def Header.unitLength (h : Header) : Nat :=
  h.stop - (h.id.start + h.format.lengthSize)

/-- Layout specified from the decoded fields. V4 has no unit type byte. -/
def Header.image (h : Header) (e : Wire.Endian) : List UInt8 :=
  let n := Wire.encode e
  let w := h.format.offsetSize
  let len := match h.format with
    | .dwarf32 => n 4 h.unitLength
    | .dwarf64 => n 4 0xffffffff ++ n 8 h.unitLength
  let fields := match h.version with
    | .v4 => n 2 4 ++ n w h.abbrevOffset ++ n 1 h.addressSize
    | .v5 => n 2 5 ++ n 1 h.kind.number ++ n 1 h.addressSize ++ n w h.abbrevOffset
  let extra := match h.kind with
    | .compile | .partialUnit => []
    | .skeleton id | .splitCompile id => n 8 id
    | .typeUnit sig off | .splitType sig off => n 8 sig ++ n w off
  len ++ fields ++ extra

/-- Exclude modular truncation by the radix encoder and reserved lengths. -/
def Header.representable (h : Header) : Bool :=
  let bound := 256 ^ h.format.offsetSize
  h.addressSize < 256 && h.abbrevOffset < bound &&
    h.unitLength < (if h.format == .dwarf32 then 0xfffffff0 else bound) &&
    match h.kind with
    | .compile | .partialUnit => true
    | .skeleton id | .splitCompile id => id < 2 ^ 64
    | .typeUnit sig off | .splitType sig off => sig < 2 ^ 64 && off < bound

/-- Exact bytes in the original section, with an in-bounds contribution. -/
def Header.Encoded (h : Header) (e : Wire.Endian) (bytes : ByteArray) : Prop :=
  h.representable ∧ h.first ≤ h.stop ∧ h.stop ≤ bytes.size ∧
    (bytes.extract h.id.start h.first).data.toList = h.image e

instance (h e bytes) : Decidable (Header.Encoded h e bytes) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

end Silmaril.Dwarf.Info
