module
public import Silmaril.Formats.Sqlite.Integrity.Check.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! Atomic diagnostics for a single SQLite database. Projection precedes the
error limit, and the limit precedes SQL row formatting. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Report

inductive Issue where
  | ownership (problem : Ownership.Diagnostic)
  | count (index : String)
  | notNull (table column : String) (ordinal : Nat)
  | check (table : String) (ordinal : Nat)
  | missing (index : String) (ordinal : Nat)
  | duplicate (index : String) (ordinal : Nat)
  | primaryOrder (table : String) (ordinal : Nat)
  deriving DecidableEq, Repr

def Issue.shared : Issue → Bool
  | .missing .. | .duplicate .. | .primaryOrder .. => false
  | _ => true

def project : Profile → List Issue → List Issue
  | .full, xs => xs
  | .quick, xs => xs.filter Issue.shared

/-- Validity relative to a completed trace and the obligations of the mode. -/
def Clean (p : Profile) (xs : List Issue) : Prop :=
  ∀ i ∈ xs, p = .quick ∧ i.shared = false

def defaultLimit : Nat := 100

/-- Zero selects SQLite's default. There is no zero-error observation. -/
def effective (n : Nat) : Nat := if n = 0 then defaultLimit else n

inductive Budget where
  | limited (n : Nat)
  | unlimited
  deriving DecidableEq, Repr

structure Request where
  table : Option String := none
  budget : Budget := .limited defaultLimit
  deriving DecidableEq, Repr

/-- Interpret a decimal or hexadecimal integer pragma token with optional
unary sign. SQLite passes the unsigned token to GetInt32. Preserve the
spelling for the table fallback. Quoted arguments go directly to Request.table. -/
def integer? (token : String) : Option Request := do
  let raw := if token.startsWith "-" || token.startsWith "+" then
    (token.drop 1).toString else token
  let hex := raw.startsWith "0x" || raw.startsWith "0X"
  let digits := if hex then raw.toList.drop 2 else raw.toList
  guard (!digits.isEmpty && digits.all (if hex then Char.isHexDigit else Char.isDigit))
  let n := digits.foldl (fun acc c =>
    let d := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
    min 2147483648 (acc * (if hex then 16 else 10) + d)) 0
  if n ≤ 2147483647 then return { budget := .limited n }
  return { table := some (if token.startsWith "+" then raw else token) }

/-- The exact total is additional information from the complete traversal. -/
structure View where
  issues : List Issue
  total : Nat
  deriving DecidableEq, Repr

def View.truncated (v : View) : Bool := v.issues.length < v.total

def View.cap (n : Nat) (v : View) : View := { v with issues := v.issues.take n }

/-- Information order for one profile and scope. The strong side knows at
least as many of the same ordered issues. -/
def View.Refines (strong weak : View) : Prop :=
  weak.total = strong.total ∧ weak.issues <+: strong.issues

def observe (p : Profile) (b : Budget) (xs : List Issue) : View :=
  let ys := project p xs
  let complete := View.mk ys ys.length
  match b with
  | .limited n => complete.cap (effective n)
  | .unlimited => complete

inductive Stop where
  | unsupported (reason : String)
  | noSuchTable (name : String)
  | exhausted (requiredBytes : Nat)
  deriving DecidableEq, Repr

abbrev Result := Except Stop View

/-- Only a completed, empty observation is a pass. -/
def Passed (r : Result) : Prop := r = .ok ⟨[], 0⟩

def Issue.message : Issue → String
  | .ownership (.invalidPage n) => s!"invalid page number {n}"
  | .ownership (.secondReference n) => s!"2nd reference to page {n}"
  | .ownership (.neverUsed n) => s!"Page {n}: never used"
  | .ownership (.pointerMapReferenced n) => s!"Page {n}: pointer map referenced"
  | .count idx => s!"wrong # of entries in index {idx}"
  | .notNull t c _ => s!"NULL value in {t}.{c}"
  | .check t _ => s!"CHECK constraint failed in {t}"
  | .missing idx n => s!"row {n} missing from index {idx}"
  | .duplicate idx _ => s!"non-unique entry in index {idx}"
  | .primaryOrder t _ => s!"row not in PRIMARY KEY order for {t}"

def Issue.btree : Issue → Bool
  | .ownership _ => true
  | _ => false

/-- SQLite emits the leading b-tree errors together in one multi-line row. -/
def View.rows (v : View) : List String :=
  if v.total = 0 ∧ v.issues = [] then ["ok"]
  else
    let physical := v.issues.takeWhile Issue.btree
    let logical := (v.issues.dropWhile Issue.btree).map Issue.message
    if physical.isEmpty then logical
    else ("*** in database main ***\n" ++ String.intercalate "\n" (physical.map Issue.message))
      :: logical

end Silmaril.Formats.Sqlite.Integrity.Report
