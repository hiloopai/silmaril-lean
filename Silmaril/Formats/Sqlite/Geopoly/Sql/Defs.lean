module

public import Init.Data.Rat

/-! # Observable scalar Geopoly predicate branches in SQLite 3.54.1

Source pin: SQLite Git 57520227c95396ce39ba6ecaac8d475b78dd3964,
Fossil 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76.
The caller supplies the outcomes of argument decoding and the polygon sweep.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Geopoly.Sql

/-- Observation at the SQL scalar function boundary. -/
inductive Result where
  | integer (value : Nat)
  | null
  | noMemory
  deriving DecidableEq, Repr

/-- The observable outcomes of `geopolyFuncParam` at these scalar call sites.
    `missing` records a null pointer with no error set, including SQL NULL and
    rejected arguments. `noMemory` records an explicit call to
    `sqlite3_result_error_nomem`. -/
inductive Argument (α : Type) where
  | decoded (value : α)
  | missing
  | noMemory

/-- What the sweep reported before the final return-code branch of
    `geopolyOverlap`. The flags are `aOverlap[1]`, `aOverlap[2]`, and
    `aOverlap[3]`, in that order. -/
inductive Sweep where
  | noMemory
  | crossing
  | masks (firstOnly secondOnly both : Bool)

def Sweep.overlap : Sweep → Result
  | .noMemory => .noMemory
  | .crossing => .integer 1
  | .masks _ _ false => .integer 0
  | .masks true true true => .integer 1
  | .masks false true true => .integer 2
  | .masks true false true => .integer 3
  | .masks false false true => .integer 4

/-- Run the scalar wrapper for `geopoly_overlap`. The sweep is called only
    when both polygon decodes succeed. -/
def overlap {α : Type} (a b : Argument α) (sweep : α → α → Sweep) : Result :=
  match a, b with
  | .noMemory, _ | _, .noMemory => .noMemory
  | .decoded p, .decoded q => (sweep p q).overlap
  | _, _ => .null

/-- The wrapper for `geopoly_within(P1,P2)`, with P1 the candidate inner polygon. -/
def within {α : Type} (a b : Argument α) (sweep : α → α → Sweep) : Result :=
  match overlap a b sweep with
  | .integer 2 => .integer 1
  | .integer 4 => .integer 2
  | .integer _ => .integer 0
  | .null => .null
  | .noMemory => .noMemory

abbrev Point := Rat × Rat

 /-- Decoded vertices with the minimum count admitted by the scalar decoder.
    The closing vertex is implicit. This type imposes no topology checks. -/
structure Ring where
  first : Point
  second : Point
  third : Point
  rest : List Point := []

inductive EdgeCode where
  | clear
  | beneath
  | onSegment
  deriving DecidableEq

/-- Exact arithmetic version of `pointBeneathLine`. Nonvertical edges count
    crossings over a half-open x-range. The starting vertex and vertical
    segments have explicit boundary branches. -/
def pointBeneathLine (p a b : Point) : EdgeCode :=
  if p.1 = a.1 ∧ p.2 = a.2 then .onSegment
  else if a.1 = b.1 then
    if p.1 = a.1 ∧ min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 then .onSegment else .clear
  else if min a.1 b.1 < p.1 ∧ p.1 ≤ max a.1 b.1 then
    let y := a.2 + (b.2 - a.2) * (p.1 - a.1) / (b.1 - a.1)
    if p.2 = y then .onSegment else if p.2 < y then .beneath else .clear
  else .clear

/-- Map the per-edge observations in `geopolyContainsPointFunc` to a point
    result. A boundary hit takes precedence over the crossing parity. -/
def pointCode (edgeCodes : List EdgeCode) : Nat :=
  if .onSegment ∈ edgeCodes then 1
  else if (edgeCodes.filter (· == .beneath)).length % 2 = 0 then 0 else 2

/-- Exact arithmetic model for already decoded vertices and effective query
    coordinates. -/
def containsPoint (polygon : Argument Ring) (p : Point) : Result :=
  match polygon with
  | .missing => .null
  | .noMemory => .noMemory
  | .decoded ring =>
    let tail := ring.second :: ring.third :: ring.rest
    .integer (pointCode (((ring.first :: tail).zip (tail ++ [ring.first])).map
      (fun (start, stop) => pointBeneathLine p start stop)))

end Silmaril.Formats.Sqlite.Geopoly.Sql
