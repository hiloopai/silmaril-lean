module
public import Silmaril.Formats.Sqlite.Schema.Clustered.Defs
public import Silmaril.Formats.Sqlite.Integrity.Report.Defs

/-! Opt-in reports for the single STRICT WITHOUT ROWID primary tree.
The schema binding and typed row projection belong to Schema.Clustered. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Clustered

open Schema.Clustered (Binding OrderedKeys UniqueKeys)
open BTree.Wire.Tree (Limits)

/-- Compare consecutive keys, advancing even on failure. The ordinal
identifies the current row in traversal order, including interior rows. -/
def orderIssues (table : String) (ordinal : Nat) : List Key → List Report.Issue
  | [] | [_] => []
  | prev :: curr :: rest =>
    let tail := orderIssues table (ordinal + 1) (curr :: rest)
    if prev < curr then tail else .primaryOrder table ordinal :: tail

/-- The sole primary tree is the table. There are no separate count or
lookup obligations, and the projected row type enforces the column checks. -/
def trace (table : String) (rows : List Schema.Clustered.Row) : List Report.Issue :=
  orderIssues table 2 (rows.map Schema.Clustered.Row.key)

inductive Stop where
  | physical (why : WholeImage.Stop)
  | declaration (why : Schema.Clustered.Refusal)
  | projection
  deriving DecidableEq, Repr

variable {file : Bytes} {limits : Limits} {s : WholeImage.Snapshot file limits}

/-- Even quick check requires a successful projection of the entire assembly. -/
def inspect (b : Binding s) : Except Stop (List Report.Issue) :=
  match b.rows? with
  | none => .error .projection
  | some rows => .ok (trace b.names.owner rows)

def check (b : Binding s) (p : Profile) (budget : Report.Budget := .limited Report.defaultLimit) :
    Except Stop Report.View :=
  (inspect b).map (Report.observe p budget)

def run (file : Bytes) (p : Profile) (budget : Report.Budget := .limited Report.defaultLimit)
    (limits : Limits := {}) : Except Stop Report.View :=
  match WholeImage.read file limits with
  | .error why => .error (.physical why)
  | .ok s => match Schema.Clustered.bind s with
    | .error why => .error (.declaration why)
    | .ok b => check b p budget

/-- The projection premise includes exact width, integer primary terms,
and the nullable integer tail. Full adds ordered and globally unique keys. -/
def Valid (b : Binding s) (p : Profile) : Prop :=
  ∃ rows, b.rows? = some rows ∧ (p = .full → OrderedKeys rows ∧ UniqueKeys rows)

end Silmaril.Formats.Sqlite.Integrity.Clustered
