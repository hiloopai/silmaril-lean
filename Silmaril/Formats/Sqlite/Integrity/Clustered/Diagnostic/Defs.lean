module
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Defs

/-! Opt-in diagnostics over raw INTEGER/NULL records of the bound primary
tree. Missing primary terms have no interpretation as a typed clustered row. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic
open Schema.Clustered (Names Binding)
open BTree.Wire.Tree (Entry Limits)

/-- Physical slots. NULL in either of the first two is an error. -/
structure Terms where
  b : Option Int64
  a : Option Int64
  v : Option Int64
  deriving DecidableEq, Repr

def embed (r : Schema.Clustered.Row) : Terms := ⟨some r.b, some r.a, r.v⟩

def value (x : Option Int64) : Value := (x.map Value.integer).getD .null

def Terms.physical (t : Terms) : List Value := [value t.b, value t.a, value t.v]

def integer? : Value → Option (Option Int64)
  | .integer x => some (some x)
  | .null => some none
  | _ => none

def decodeTerms? (xs : List Value) : Option Terms := do
  let [b, a, v] := xs | none
  return ⟨← integer? b, ← integer? a, ← integer? v⟩

/-- For these three fields SQLite's fast comparator expects one-byte
serial types. Require the ordinary four-byte record header. -/
def record? (e : Entry) : Option Terms := do
  let .indexRecord raw := e | none
  guard (raw.head? == some 4)
  let xs ← Record.decode? .utf8 (Bytes.ofList raw)
  decodeTerms? xs.toList

variable {file : Bytes} {limits : Limits} {s : WholeImage.Snapshot file limits}

def terms? (b : Binding s) : Option (List Terms) :=
  b.tree.assembly.entries.mapM record?

def scalar : Option Int64 → Scalar
  | none => ⊥
  | some i => i.toInt

/-- Raw comparison operands only. The nullable payload never participates. -/
def Terms.pair (t : Terms) : List Scalar := [scalar t.b, scalar t.a]

/-- SQLite tests the first saved register for NULL, even beyond the first row. -/
def order (n : Names) (k : Nat) (prev : Option Terms) (curr : Terms) : List Report.Issue :=
  match prev with
  | none => []
  | some t =>
    if t.b = none ∨ t.pair < curr.pair then [] else [.primaryOrder n.owner k]

/-- NOT NULL checks follow declaration order, not the physical slot order. -/
def nulls (n : Names) (k : Nat) (t : Terms) : List Report.Issue :=
  (if t.a = none then [.notNull n.owner n.a k] else []) ++
  (if t.b = none then [.notNull n.owner n.b k] else [])

/-- Always replace the saved operands, even after a failed comparison. -/
def walk (n : Names) (k : Nat) (prev : Option Terms) : List Terms → List Report.Issue
  | [] => []
  | t :: ts => order n k prev t ++ nulls n k t ++ walk n (k+1) (some t) ts

def trace (n : Names) (ts : List Terms) : List Report.Issue := walk n 1 none ts

/-- Requires the existing physical snapshot and checked declaration.
Any unsupported record stops the whole observation at every budget. -/
def check (b : Binding s) (p : Profile) (budget : Report.Budget := .limited Report.defaultLimit) :
    Except Stop Report.View :=
  match terms? b with
  | none => .error .projection
  | some ts => .ok (Report.observe p budget (trace b.names ts))

end Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic
