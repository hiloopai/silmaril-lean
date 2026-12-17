module

/-! # Fixed unsigned view encodings used by the GCC 14.2 DWARF emitter -/

@[expose] public section
namespace Silmaril.Dwarf.Info.GnuViews

inductive Width where
  | data1 | data2 | data4 | data8
  deriving DecidableEq, Repr

def Width.bytes : Width → Nat
  | .data1 => 1
  | .data2 => 2
  | .data4 => 4
  | .data8 => 8

def Width.form : Width → Nat
  | .data1 => 0x0b
  | .data2 => 0x05
  | .data4 => 0x06
  | .data8 => 0x07

def Width.ofForm : Nat → Option Width
  | 0x0b => some .data1
  | 0x05 => some .data2
  | 0x06 => some .data4
  | 0x07 => some .data8
  | _ => none

end Silmaril.Dwarf.Info.GnuViews
