module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Defs

/-! Opt-in child-to-parent lookup on stored STRICT ANY values. The parent
declaration, single named UNIQUE target and callbacks are unchanged. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.AnyToText

open TextNoCase (parent sem model fold)

abbrev child : TableSchema Affinity Unit :=
  { TextNoCase.child with
    column := fun _ => { name := "x", type := .strict .any, collation := some "rtrim" } }

structure Store where
  c : CheckedTable model sem child
  p : CheckedTable model sem parent

def Store.snapshot (d : Store) : Snapshot model sem where
  tables n := if n == "c" then some ⟨child, d.c⟩ else if n == "p" then some ⟨parent, d.p⟩ else none
  objects := {}

def pairs : List (child.Index × parent.Index) := [(0, 0)]
def rel := relation (child := child) (parent := parent) model sem pairs

def supported : SqlValue → Bool
  | .integer _ => true
  | v => TextNoCase.supported v

def Store.admitted (d : Store) : Bool :=
  d.c.rows.all (fun c => supported (c.get 0)) &&
    d.p.rows.all (fun p => TextNoCase.supported (p.get 0))

/-- The magnitude is taken in unbounded arithmetic, including at -2^63. -/
def decimalChars (i : Int64) : List Char :=
  (if i.toInt < 0 then ['-'] else []) ++ Nat.toDigits 10 i.toInt.natAbs

def decimalBytes (i : Int64) : List UInt8 :=
  (decimalChars i).map fun c => c.val.toUInt8

/-- Only integer children use decimal conversion. Stored text retains its spelling. -/
def matchesKey : SqlValue → SqlValue → Bool
  | .integer i, .text p => decimalBytes i == p.bytes.data.toList
  | .text c, .text p => fold c == fold p
  | _, _ => false

def satisfied (d : Store) (c : TableRow model child) : Bool :=
  model.isNull (c.get 0) || d.p.rows.any fun p => matchesKey (c.get 0) (p.get 0)

def violations (d : Store) : List (TableRow model child) :=
  d.c.rows.filter fun c => !satisfied d c

end Silmaril.SQLite.Relational.ForeignKey.AnyToText
