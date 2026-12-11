module

public import Silmaril.Computability.Pds.Saturation.Thms

/-!
# The obligation-set dynamic program

[`Saturation.leadSets`](../Saturation/Defs.lean) computes the obligation sets a word leads
to by recursing on the word and taking `List.sections` over an edge's targets. That
**materializes a recursive Cartesian product**: the same obligation set reached by different
choices appears once per choice, and the intermediate lists carry duplicates, so the work is
governed by the product of the per-target counts rather than by the number of distinct sets.

This module replaces that with a finite dynamic program:

* it works **right to left** on the word, computing **one table for all states per suffix**
  (`leadTable`), so a suffix's obligation sets are computed once rather than once per
  occurrence;
* it combines a rule's or an edge's obligations by an **incremental fold** (`joinAll`), one
  item at a time, never materializing a Cartesian choice over the items;
* it **canonicalizes and deduplicates at every intermediate step** (`joinStep`), so every
  accumulator and every table entry is a deduplicated list of canonical subsets of the
  state list and therefore has at most `2 ^ |states|` elements
  (`Thms.length_le_two_pow`).

`Thms.mem_leadSetsDp_iff` proves it computes exactly `Automaton.Leads`, up to the
canonicalization of the obligation set — which is the equality the rest of the development
already works with, since `Saturation.satCandidates` canonicalizes its obligation sets too.

## The master fold lemma

`joinAll` is stated for an arbitrary index type and an arbitrary `opts` function, so one
lemma (`Thms.mem_joinAll_iff`) serves both uses: folding an edge's targets against the
previous suffix's table, and folding a rule's targets against the per-word tables. That is
what makes the optimized `satStep` below cheap to justify.

## Costs

`joinStepCost`, `joinAllCost`, `layerCost` and `leadTableCost` are an **explicit cost
recurrence**: `joinStepCost` charges one join per pair and one comparison per pair of
results for the deduplication, and the others sum those up. `Thms.joinAllCost_le`,
`Thms.layerCost_le` and `Thms.leadTableCost_le` prove closed-form bounds for them in terms
of `|states|`, `|A.edges|`, the maximum out-degree and `|w|`.

**These are counts of a defined abstract operation, not a measured runtime.** No machine
model charges them, nothing here is an encoding, and **no complexity-class claim follows**:
see [docs/projects/computability/pds-obligation-table.md](../../../../docs/projects/computability/pds-obligation-table.md).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Obligation

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation

universe u v w

variable {S : Type u} {Γ : Type v} {α : Type w}

/-- A table of obligation sets, one entry per state. -/
abbrev Table (S : Type u) := List (S × List (List S))

section Executable

variable [DecidableEq S]

/-- The entry of a state, or no obligation set at all when the state is absent. -/
def tableLookup : Table S → S → List (List S)
  | [], _ => []
  | (p, Ts) :: rest, q => if p = q then Ts else tableLookup rest q

/-- Join one item's obligation sets into the accumulator: every pairwise union,
canonicalized against the state list and deduplicated. Canonicalization and deduplication
happen **at this step**, not at the end, so the accumulator never grows past the number of
subsets of the state list. -/
def joinStep (states : List S) (acc opts : List (List S)) : List (List S) :=
  (acc.flatMap fun a => opts.map fun o => canon states (a ++ o)).dedup

/-- The accumulator a fold starts from: the one empty obligation set. -/
def joinStart (states : List S) : List (List S) := [canon states []]

/-- Fold a list of items into their joined obligation sets, one item at a time. No Cartesian
product over the items is ever built. -/
def joinAll (states : List S) (opts : α → List (List S)) :
    List α → List (List S) → List (List S)
  | [], acc => acc
  | a :: as, acc => joinAll states opts as (joinStep states acc (opts a))

/-! ## The table per suffix -/

variable [DecidableEq Γ]

/-- The edges out of `q` reading `γ`. -/
def edgesFrom (A : Automaton S Γ) (q : S) (γ : Γ) : List (Edge S Γ) :=
  A.edges.filter fun e => e.source == q && e.letter == γ

/-- One layer: the table for `γ :: w`, from the table for `w`. -/
def layer (states : List S) (A : Automaton S Γ) (tab : Table S) (γ : Γ) : Table S :=
  states.map fun q =>
    (q, ((edgesFrom A q γ).flatMap fun e =>
      joinAll states (tableLookup tab) e.targets (joinStart states)).dedup)

/-- The table for the empty suffix: reading nothing leaves the state itself. -/
def baseTable (states : List S) : Table S :=
  states.map fun q => (q, [canon states [q]])

/-- The dynamic program, right to left over the word: one table per suffix, each computed
once from the next. -/
def leadTable (states : List S) (A : Automaton S Γ) : List Γ → Table S
  | [] => baseTable states
  | γ :: w => layer states A (leadTable states A w) γ

/-- The canonical obligation sets reading `w` from `q`. -/
def leadSetsDp (states : List S) (A : Automaton S Γ) (q : S) (w : List Γ) :
    List (List S) :=
  tableLookup (leadTable states A w) q

/-! ## The optimized saturation round

The same incremental fold applied to a rule's targets, each against the dynamic program for
its own replacement word. `Thms.mem_satCandidatesDp_iff` matches
`Saturation.mem_satCandidates_iff` exactly, so the optimized round is interchangeable with
the original. The original enumeration is **not** called here. -/

variable {P X : Type u} [DecidableEq P] [DecidableEq X]

/-- The obligation sets a rule's targets jointly lead to, folded incrementally. -/
def ruleSets (states : List ((P ⊕ X))) (A : Automaton (P ⊕ X) Γ) (r : Rule P Γ) :
    List (List (P ⊕ X)) :=
  joinAll states
    (fun tg => leadSetsDp states A (Sum.inl (Target.location tg)) (Target.push tg))
    r.targets (joinStart states)

/-- The edges one optimized saturation round proposes. -/
def satCandidatesDp (states : List ((P ⊕ X))) (s : System P Γ)
    (A : Automaton (P ⊕ X) Γ) : List (Edge ((P ⊕ X)) Γ) :=
  s.rules.flatMap fun r =>
    (ruleSets states A r).map fun T => ⟨Sum.inl r.source, r.pop, T⟩

/-- One optimized saturation round. -/
def satStepDp (states : List ((P ⊕ X))) (s : System P Γ) (A : Automaton (P ⊕ X) Γ) :
    Automaton (P ⊕ X) Γ :=
  { A with edges := satCandidatesDp states s A ∪ A.edges }

/-! ## The cost recurrence

An explicit count of joins and deduplication comparisons. These are definitions, not
measurements: nothing charges them to a machine. -/

/-- The cost one fold step is charged at the sizes the cardinality bound allows: `N` joins
per accumulator element and `N²` comparisons for the deduplication, with `N` a bound on both
list lengths. -/
abbrev stepBound (N : Nat) : Nat := N * N + N * N * (N * N)

/-- One join per pair, and one comparison per pair of results for the deduplication. -/
def joinStepCost (acc opts : List (List S)) : Nat :=
  acc.length * opts.length + acc.length * opts.length * (acc.length * opts.length)

/-- The cost of a fold: the sum of its steps' costs. -/
def joinAllCost (states : List S) (opts : α → List (List S)) :
    List α → List (List S) → Nat
  | [], _ => 0
  | a :: as, acc =>
      joinStepCost acc (opts a) +
        joinAllCost states opts as (joinStep states acc (opts a))

/-- The cost of one layer: the folds of every edge out of every state, plus one comparison
per pair of the entry's results for its deduplication. -/
def layerCost (states : List S) (A : Automaton S Γ) (tab : Table S) (γ : Γ) : Nat :=
  (states.map fun q =>
    ((edgesFrom A q γ).map fun e =>
      joinAllCost states (tableLookup tab) e.targets (joinStart states)).sum +
      (tableLookup (layer states A tab γ) q).length *
        (tableLookup (layer states A tab γ) q).length).sum

/-- The cost of the whole dynamic program: the sum of its layers' costs. -/
def leadTableCost (states : List S) (A : Automaton S Γ) : List Γ → Nat
  | [] => 0
  | γ :: w => layerCost states A (leadTable states A w) γ + leadTableCost states A w

end Executable

end Silmaril.Computability.Pds.Obligation
