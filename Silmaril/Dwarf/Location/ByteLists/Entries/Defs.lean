module

public import Silmaril.Dwarf.Location.Sections.Defs

/-! # Wire productions for DWARF 4 and 5 location list entries -/

@[expose] public section

namespace Silmaril.Dwarf.Location.ByteLists

open Wire (Cursor)

/-- Keep indices unresolved while scanning unrelated lists. -/
inductive Form where
  | offsets | indexes | indexLength | addresses | addressLength
  deriving Repr, DecidableEq

inductive Change where
  | base (indexed : Bool) (operand : Nat)
  | bounded (form : Form) (first second : Nat) (expr : Cursor)

inductive Record where
  | stop
  | defaultLoc (expr : Cursor)
  | change (item : Change)

/-- Relational wire grammar. Fixed fields name their exact digits. LEB fields
permit redundant zero extension inside Wire's ten-byte, 64-bit profile. -/
abbrev Digits := Cursor → Nat → Cursor → Prop

def fixedDigits (n : Nat) : Digits := Wire.Field .little n

def lebDigits (c : Cursor) (n : Nat) (r : Cursor) : Prop :=
  n < 2 ^ 64 ∧ ∃ ds, Wire.LebField 10 c ds r ∧ ds.unsigned = n

def Counted (lengthField : Digits) (c block r : Cursor) : Prop :=
  ∃ n mid, lengthField c n mid ∧ Wire.Partition mid block r n

def BaseField (indexed : Bool) (field : Digits) (c : Cursor) (row : Record)
    (r : Cursor) : Prop :=
  ∃ n, field c n r ∧ row = .change (.base indexed n)

def BoundedFields (form : Form) (fst snd : Digits) (c : Cursor) (row : Record)
    (r : Cursor) : Prop :=
  ∃ a m b k block, fst c a m ∧ snd m b k ∧ Counted lebDigits k block r ∧
    row = .change (.bounded form a b block)

/-- DWARF 5 §§2.6.2 and 7.7.3. A reserved tag has no production. -/
def Operands (s : Size) (c : Cursor) (row : Record) (r : Cursor) : Nat → Prop
  | 0 => row = .stop ∧ c = r
  | 1 => BaseField true lebDigits c row r
  | 2 => BoundedFields .indexes lebDigits lebDigits c row r
  | 3 => BoundedFields .indexLength lebDigits lebDigits c row r
  | 4 => BoundedFields .offsets lebDigits lebDigits c row r
  | 5 => ∃ block, Counted lebDigits c block r ∧ row = .defaultLoc block
  | 6 => BaseField false (fixedDigits s.bytes) c row r
  | 7 => BoundedFields .addresses (fixedDigits s.bytes) (fixedDigits s.bytes) c row r
  | 8 => BoundedFields .addressLength (fixedDigits s.bytes) lebDigits c row r
  | _ => False

/-- DWARF 4 §§2.6.2 and 7.7.3. Only ordinary pairs carry a counted block. -/
def Legacy (s : Size) (a b : Nat) (c : Cursor) (row : Record) (r : Cursor) : Prop :=
  (a = 0 ∧ b = 0 ∧ row = .stop ∧ c = r) ∨
  (a = s.modulus - 1 ∧ row = .change (.base false b) ∧ c = r) ∨
  ((a ≠ 0 ∨ b ≠ 0) ∧ a ≠ s.modulus - 1 ∧
    ∃ block, Counted (fixedDigits 2) c block r ∧ row = .change (.bounded .offsets a b block))

def RecordBytes (v : Version) (s : Size) (c : Cursor) (row : Record) (r : Cursor) : Prop :=
  match v with
  | .v4 => ∃ a m b k, fixedDigits s.bytes c a m ∧ fixedDigits s.bytes m b k ∧
      Legacy s a b k row r
  | .v5 => ∃ tag m, fixedDigits 1 c tag m ∧ Operands s m row r tag

def readBlock (len : DecodeM Nat) : DecodeM Cursor := do
  field (Wire.take (← len))

def readBase (indexed : Bool) (operand : DecodeM Nat) : DecodeM Record := do
  return .change (.base indexed (← operand))

def readBounded (form : Form) (fst snd : DecodeM Nat) : DecodeM Record := do
  let a ← fst
  let b ← snd
  return .change (.bounded form a b (← readBlock unsigned))

def readOperands (s : Size) : Nat → DecodeM Record
  | 0 => pure .stop
  | 1 => readBase true unsigned
  | 2 => readBounded .indexes unsigned unsigned
  | 3 => readBounded .indexLength unsigned unsigned
  | 4 => readBounded .offsets unsigned unsigned
  | 5 => do return .defaultLoc (← readBlock unsigned)
  | 6 => readBase false (fixed s.bytes)
  | 7 => readBounded .addresses (fixed s.bytes) (fixed s.bytes)
  | 8 => readBounded .addressLength (fixed s.bytes) unsigned
  | tag => throw (.unsupportedListOp tag)

def readLegacy (s : Size) (a b : Nat) : DecodeM Record := do
  if a = 0 ∧ b = 0 then return .stop
  if a = s.modulus - 1 then return .change (.base false b)
  return .change (.bounded .offsets a b (← readBlock (fixed 2)))

def readRecord (v : Version) (s : Size) : DecodeM Record :=
  match v with
  | .v4 => do readLegacy s (← fixed s.bytes) (← fixed s.bytes)
  | .v5 => do readOperands s (← fixed 1)

end Silmaril.Dwarf.Location.ByteLists
