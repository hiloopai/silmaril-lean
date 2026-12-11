module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Scalar

/-! Stored values of a single explicit FK with inherited parent UNIQUE
collation. No external indexes or collation replacements. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.TextNoCase

def key : Key (Fin 1) := ⟨0, []⟩
def fk : ForeignKey (Fin 1) := ⟨key, "p", ⟨"k", []⟩⟩

abbrev schema (isParent : Bool) : TableSchema Affinity Unit where
  mode := .strict
  width := 1
  column _ := {
    name := if isParent then "k" else "x"
    type := .strict .text
    collation := some (if isParent then "nocase" else "rtrim") }
  uniqueNames := by cases isParent <;> decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial
  uniqueKeys := if isParent then [key] else []
  foreignKeys := if isParent then [] else [fk]

abbrev parent := schema true
abbrev child := schema false
abbrev model := ValueModel.sqlValue

/-- Both callbacks are used only on the admitted domain. -/
def sem : TableSemantics SqlValue Affinity Unit where
  evalGenerated _ _ := none
  evalCheck _ _ := none
  keyEqual kind coll a b := compareChild kind coll a b == some true
  foreignEqual kind coll a b := compareChild kind coll a b == some true

structure Store where
  c : CheckedTable model sem child
  p : CheckedTable model sem parent

def Store.snapshot (d : Store) : Snapshot model sem where
  tables n := if n == "c" then some ⟨child, d.c⟩ else if n == "p" then some ⟨parent, d.p⟩ else none
  objects := {}

def pairs : List (child.Index × parent.Index) := [(0, 0)]
def rel := relation (child := child) (parent := parent) model sem pairs

/-- STRICT TEXT constrains the storage class but does not validate text bytes. -/
def supported : SqlValue → Bool
  | .null => true
  | .text t => t.encoding == .utf8 && (String.fromUTF8? t.bytes).isSome &&
      !t.bytes.data.toList.contains 0
  | _ => false

/-- Check both populations even when one is empty or only has NULLs. -/
def Store.admitted (d : Store) : Bool :=
  d.c.rows.all (fun c => supported (c.get 0)) && d.p.rows.all (fun p => supported (p.get 0))

def fold (t : Text) : List UInt8 :=
  t.bytes.data.toList.map fun b => if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- Only two non-NULL text values can match. -/
def Matches : SqlValue → SqlValue → Prop
  | .text a, .text b => fold a = fold b
  | _, _ => False

def Satisfied (d : Store) (c : TableRow model child) : Prop :=
  c.get 0 = .null ∨ ∃ p ∈ d.p.rows, Matches (c.get 0) (p.get 0)

end Silmaril.SQLite.Relational.ForeignKey.TextNoCase
