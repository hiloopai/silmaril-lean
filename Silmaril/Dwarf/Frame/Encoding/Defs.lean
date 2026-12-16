module

public import Silmaril.Dwarf.Frame.Decoder.Defs

/-!
# Independent encodings for standard call-frame records

Named DWARF instructions specify their numeric code and a relation on byte
fields. These conditions use neither the reader's table nor operand patterns.
-/

@[expose] public section
namespace Silmaril.Dwarf.Frame.Encoding

open Wire (Cursor Endian Field)

def Unsigned (c : Cursor) (x : Nat) (r : Cursor) : Prop :=
  x < 2^64 ∧ ∃ ds, Wire.LebField 10 c ds r ∧ ds.unsigned = x

def Signed (c : Cursor) (x : Int) (r : Cursor) : Prop :=
  -(2^63) ≤ x ∧ x < 2^63 ∧ ∃ ds, Wire.LebField 10 c ds r ∧ ds.signed = x

def Block (c : Cursor) (bs : List UInt8) (r : Cursor) : Prop :=
  ∃ mid slice, Unsigned c bs.length mid ∧ Wire.Partition mid slice r bs.length ∧ slice.bytes = bs

/-- An encoding form, including the six-bit argument in the primary classes. -/
inductive Form where
  | advanceLoc (delta : Fin 64)
  | offset (reg : Fin 64)
  | restore (reg : Fin 64)
  | nop | setLoc | advanceLoc1 | advanceLoc2 | advanceLoc4
  | offsetExtended | restoreExtended | undefined | sameValue | register
  | rememberState | restoreState | defCfa | defCfaRegister | defCfaOffset
  | defCfaExpression | expression | offsetExtendedSf | defCfaSf | defCfaOffsetSf
  | valOffset | valOffsetSf | valExpression
  deriving DecidableEq, Repr

/-- DWARF 5 §7.24, Table 7.29 and DWARF 4 §7.23, Figure 40.
There are no constructors for reserved or ABI-defined codes. -/
def Form.number : Form → Nat
  | .advanceLoc d => 1 * 64 + d.val
  | .offset r => 2 * 64 + r.val
  | .restore r => 3 * 64 + r.val
  | .nop => 0x00
  | .setLoc => 0x01
  | .advanceLoc1 => 0x02
  | .advanceLoc2 => 0x03
  | .advanceLoc4 => 0x04
  | .offsetExtended => 0x05
  | .restoreExtended => 0x06
  | .undefined => 0x07
  | .sameValue => 0x08
  | .register => 0x09
  | .rememberState => 0x0a
  | .restoreState => 0x0b
  | .defCfa => 0x0c
  | .defCfaRegister => 0x0d
  | .defCfaOffset => 0x0e
  | .defCfaExpression => 0x0f
  | .expression => 0x10
  | .offsetExtendedSf => 0x11
  | .defCfaSf => 0x12
  | .defCfaOffsetSf => 0x13
  | .valOffset => 0x14
  | .valOffsetSf => 0x15
  | .valExpression => 0x16

/-- Field order and normalized instruction for each form (§6.4.2).
Offsets here are byte displacements. Location deltas remain unscaled. -/
def Form.Operands (form : Form) (e : Endian) (w : Width) (f : Int)
    (c : Cursor) (i : Instr) (r : Cursor) : Prop :=
  match form with
  | .nop => i = .edit .nop ∧ r = c
  | .setLoc => ∃ pc, Field e w.bytes c pc r ∧ i = .setLoc pc
  | .advanceLoc d => i = .advance d.val ∧ r = c
  | .advanceLoc1 => ∃ d, Field e 1 c d r ∧ i = .advance d
  | .advanceLoc2 => ∃ d, Field e 2 c d r ∧ i = .advance d
  | .advanceLoc4 => ∃ d, Field e 4 c d r ∧ i = .advance d
  | .defCfa => ∃ a m n, Unsigned c a m ∧ Unsigned m n r ∧ i = .edit (.cfa (.base a n))
  | .defCfaSf => ∃ a m n, Unsigned c a m ∧ Signed m n r ∧ i = .edit (.cfa (.base a (f * n)))
  | .defCfaRegister => ∃ a, Unsigned c a r ∧ i = .edit (.cfaRegister a)
  | .defCfaOffset => ∃ n, Unsigned c n r ∧ i = .edit (.cfaOffset n)
  | .defCfaOffsetSf => ∃ n, Signed c n r ∧ i = .edit (.cfaOffset (f * n))
  | .defCfaExpression => ∃ bs, Block c bs r ∧ i = .edit (.cfa (.expression bs))
  | .undefined => ∃ a, Unsigned c a r ∧ i = .edit (.column a .undefined)
  | .sameValue => ∃ a, Unsigned c a r ∧ i = .edit (.column a .sameValue)
  | .register => ∃ a m b, Unsigned c a m ∧ Unsigned m b r ∧ i = .edit (.column a (.register b))
  | .offset a => ∃ n, Unsigned c n r ∧ i = .edit (.column a.val (.offset (f * n)))
  | .offsetExtended => ∃ a m n, Unsigned c a m ∧ Unsigned m n r ∧
      i = .edit (.column a (.offset (f * n)))
  | .offsetExtendedSf => ∃ a m n, Unsigned c a m ∧ Signed m n r ∧
      i = .edit (.column a (.offset (f * n)))
  | .valOffset => ∃ a m n, Unsigned c a m ∧ Unsigned m n r ∧
      i = .edit (.column a (.valOffset (f * n)))
  | .valOffsetSf => ∃ a m n, Unsigned c a m ∧ Signed m n r ∧
      i = .edit (.column a (.valOffset (f * n)))
  | .expression => ∃ a m bs, Unsigned c a m ∧ Block m bs r ∧
      i = .edit (.column a (.expression bs))
  | .valExpression => ∃ a m bs, Unsigned c a m ∧ Block m bs r ∧
      i = .edit (.column a (.valExpression bs))
  | .restore a => i = .restore a.val ∧ r = c
  | .restoreExtended => ∃ a, Unsigned c a r ∧ i = .restore a
  | .rememberState => i = .rememberState ∧ r = c
  | .restoreState => i = .restoreState ∧ r = c

def Instruction (e : Endian) (w : Width) (f : Int) (c : Cursor) (i : Instr) (r : Cursor) : Prop :=
  ∃ form : Form, ∃ mid, Field e 1 c form.number mid ∧ form.Operands e w f mid i r

/-- A whole program of standard instructions in the admitted expression profile. -/
inductive Program (e : Endian) (w : Width) (f : Int) : Cursor → List Instr → Prop where
  | done {c : Cursor} (endPos : c.pos = c.limit) : Program e w f c []
  | next {c r : Cursor} {i : Instr} {is : List Instr}
      (head : Instruction e w f c i r) (allowed : Expression.Allowed e w i)
      (tail : Program e w f r is) : Program e w f c (i :: is)

end Silmaril.Dwarf.Frame.Encoding
