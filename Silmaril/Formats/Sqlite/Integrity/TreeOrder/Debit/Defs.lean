module
public import Silmaril.Formats.Sqlite.Integrity.TreeOrder.Defs

/-! Signed key comparisons and the budget spent before rendering. The
input is a supplied itinerary. This module reads no files or records. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit
open LeafOrder (Inversion Batch)

/-- Keep comparisons through the last paid issue. A silent comparison
costs nothing, but there is no next comparison at zero remaining slots. -/
def cut {α β : Type} (emit : α → Option β) : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: cut emit (if (emit x).isSome then n else n + 1) xs

inductive Kind where
  | last (leafRows : Nat)
  | neighbor
  | separator
  deriving DecidableEq, Repr

/-- One comparison with its original site and incoming signed upper bound.
The outgoing bound is the site's rowid, including after a failure. -/
structure Step where
  site : Inversion
  upper : Int
  kind : Kind
  deriving DecidableEq, Repr

def Step.issue? (s : Step) : Option Inversion :=
  let key := s.site.rowid.toInt
  let valid : Bool := match s.kind with
    | .last _ => key ≤ s.upper
    | _ => key < s.upper
  if valid then none else some s.site

/-- Signed comparison state along a walk. A site replaces the incoming
bound regardless of whether the comparison produced a diagnostic. -/
def Follows : Int → List Step → Int → Prop
  | bound, [], last => bound = last
  | bound, s :: xs, last => bound = s.upper ∧ Follows s.site.rowid.toInt xs last

def neighbor? (root page : Nat) (ids : Array Int64) (j : Nat) : Option Step := do
  let x ← ids[j]?
  let y ← ids[j + 1]?
  return ⟨⟨root, j, x, page⟩, y.toInt, .neighbor⟩

def neighbors (root : Nat) (b : Run) : List Step :=
  let ids := b.ids.toArray
  (List.range (ids.size - 1)).reverse.filterMap (neighbor? root b.page ids)

/-- Complete returned key and comparison itinerary. Each ancestor uses
the first key returned from the right, even if it is not the minimum.
The returned key of this complete walk is not a bounded return value. -/
def steps (root : Nat) : List Visit → Int × List Step
  | [] => (Tree.largestInt64, [])
  | v :: vs =>
    let (upper, prev) := steps root vs
    match v with
    | .leaf b =>
      let last : Step := ⟨⟨root, b.ids.length - 1, b.last, b.page⟩, upper, .last b.ids.length⟩
      (b.first.toInt, prev ++ last :: neighbors root b)
    | .separator page j k =>
      (k.toInt, prev ++ [⟨⟨root, j, k, page⟩, upper, .separator⟩])

def visited (m : Report.Budget) (xs : List Step) : List Step :=
  match m with
  | .unlimited => xs
  | .limited n => cut Step.issue? (Report.effective n) xs

/-- A relation to an independently supplied logical phase. Neither the
itinerary nor its charged prefix certifies that such a phase exists. -/
def group (xs : List Step) (logical : List Report.Issue) (p : Profile) (m : Report.Budget) : Batch :=
  let paid := (visited m xs).filterMap Step.issue?
  let tail := Report.project p logical
  match m with
  | .unlimited => ⟨paid, tail⟩
  | .limited n => ⟨paid, tail.take (Report.effective n - paid.length)⟩

end Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit
