module

public import Silmaril.Dwarf.Wire.Defs
public import Silmaril.Dwarf.Line.Machine

/-! # Sequencing DWARF fields and parsing bounded subrecords -/

@[expose] public section

namespace Silmaril.Dwarf.Line

/-- Unknown features and malformed input are separate from machine faults. -/
inductive Error where
  | wire (reason : Wire.Error)
  | unsupported (feature : String) (code : Nat)
  | malformed (field : String)
  | machine (reason : Fault)
  deriving DecidableEq, Repr

/-- A grammar over bounded Wire fields. A subrecord runs on its own cursor
and must be exhausted before the enclosing record continues. -/
inductive Grammar : Type → Type 1 where
  | value {α} (x : α) : Grammar α
  | reject {α} (reason : Error) : Grammar α
  | uint (e : Wire.Endian) (size : Nat) : Grammar Nat
  | slice (size : Nat) : Grammar Wire.Cursor
  | field {α} (reader : Wire.Reader α) : Grammar α
  | thenRead {α β} (first : Grammar α) (next : α → Grammar β) : Grammar β
  | inside {α} (body : Wire.Cursor) (g : Grammar α) : Grammar α

namespace Grammar

instance : Monad Grammar where
  pure := value
  bind := thenRead

/-- Relational interpretation. Sequencing existentially splits the record at
a cursor. Leaves use the shared Wire field contracts. -/
def Accepts {α : Type} : Grammar α → Wire.Cursor → α → Wire.Cursor → Prop
  | .value x, c, y, rest => x = y ∧ c = rest
  | .reject _, _, _, _ => False
  | .uint e n, c, x, rest => Wire.Field e n c x rest
  | .slice n, c, x, rest => Wire.Partition c x rest n
  | .field read, c, x, rest => read c = .ok (x, rest)
  | .thenRead first next, c, x, rest =>
    ∃ y mid, first.Accepts c y mid ∧ (next y).Accepts mid x rest
  | .inside body g, c, x, rest =>
    c = rest ∧ ∃ last, g.Accepts body x last ∧ last.pos = body.limit

/-- Executable interpretation, stopping at the first error. -/
def read {α : Type} : Grammar α → Wire.Cursor → Except Error (α × Wire.Cursor)
  | .value x, c => .ok (x, c)
  | .reject err, _ => .error err
  | .uint e n, c => (Wire.uint e n c).mapError .wire
  | .slice n, c => (Wire.take n c).mapError .wire
  | .field f, c => (f c).mapError .wire
  | .thenRead g next, c => do
    let (x, mid) ← g.read c
    (next x).read mid
  | .inside body g, c => do
    let (x, last) ← g.read body
    if last.pos = body.limit then .ok (x, c) else .error (.malformed "subrecord length")

end Grammar
end Silmaril.Dwarf.Line
