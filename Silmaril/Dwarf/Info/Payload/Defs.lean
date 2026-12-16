module

public import Silmaril.Dwarf.Info.Decode

/-! # Exact source bytes for DWARF 4/5 form payloads -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Payload

open Wire (Cursor Endian)

/-- Keep the actual LEB digits, including redundant extension groups. -/
def Unsigned (c : Cursor) (n : Nat) (rest : Cursor) : Prop :=
  n < 2 ^ 64 ∧ ∃ ds, Wire.LebField 10 c ds rest ∧ ds.unsigned = n

def Signed (c : Cursor) (n : Int) (rest : Cursor) : Prop :=
  -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 ∧ ∃ ds, Wire.LebField 10 c ds rest ∧ ds.signed = n

def Length (e : Endian) (width : Option Nat) (c : Cursor) (n : Nat) (rest : Cursor) : Prop :=
  match width with
  | some w => Wire.Field e w c n rest
  | none => Unsigned c n rest

/-- Byte relation independent of the parser. The cursors delimit exactly
one payload. A length-prefixed block can contain zero bytes. -/
def Encodes (e : Endian) (l : Layout) (c : Cursor) (v : Value) (rest : Cursor) : Prop :=
  match l with
  | .fixed w => ∃ n, Wire.Field e w c n rest ∧ Value.unsigned n = v
  | .address w => ∃ n, (w ∈ [1, 2, 4, 8] ∧ Wire.Field e w c n rest) ∧ Value.unsigned n = v
  | .unsignedLeb => ∃ n, Unsigned c n rest ∧ Value.unsigned n = v
  | .signedLeb => ∃ n, Signed c n rest ∧ Value.signed n = v
  | .string => ∃ bs, (0 ∉ bs ∧ Wire.AtBytes c.data c.pos (bs ++ [0]) ∧
      Wire.Advanced c rest (bs.length + 1)) ∧ Value.octets bs = v
  | .block w => ∃ n mid slice, Length e w c n mid ∧
      Wire.Partition mid slice rest n ∧ Value.octets slice.bytes = v
  | .empty x => x = v ∧ c = rest

end Silmaril.Dwarf.Info.Payload
