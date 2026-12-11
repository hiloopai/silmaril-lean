module

public import Silmaril.Computability.Pds.Solver.Thms

/-!
# A charged evaluator for the fast solver

[The fast solver](../Solver/Defs.lean) is executable, and nothing so far says what it
*costs*. The cost recurrence of [the obligation table](../Obligation/Defs.lean) charged a
defined abstract operation for one table and was not tied to an execution; this module
replaces that with an **instrumented evaluator**.

## The model

`Charged α` is a value together with the charge paid to compute it. Every function below is
the corresponding function of the fast solver, rewritten so that it

* recurses in the **same shape**, including short-circuiting (`memC` stops at a hit,
  `allTargetsC` stops at a failure), and
* pays a charge at every step: one unit per list cell visited, and `cmp` for every
  **comparison of two atoms** — two states, two letters, or two keys.

`cmp` is a parameter. Comparing two atoms is *not* unit cost: an atom is a state or a
letter of an arbitrary type, so the model leaves its comparison charge open and every bound
is linear in `cmp + 1`. Instantiating `cmp := 1` is the finite-index reading — states and
letters compared as machine words — and every bound below specializes to it. **Lists and
sets are nowhere unit cost**: membership, equality of obligation lists, canonicalization,
deduplication, union, table lookup and every scan are charged by their actual traversals.

The **erasure theorems** in `Thms` are what tie this to execution: for every instrumented
function, `.value` is *the* function of the fast solver, so the charge is the charge of
computing exactly what the solver computes. `Thms.erase_solveAndCheckC` is the top one, and
`Thms.erase_decideAcceptsFastC` identifies it with the decision of
[the bridge](../Bridge/Defs.lean) on a supplied word.

## What is charged, and what is not

Charged: table lookups and every scan, canonicalization, deduplication including obligation
list equality, the pairwise unions of the fold, the construction and scanning of candidate
edges, the per-rule replacement-word tables (each rebuilt per target, as the solver does),
the union into the edge set, the fixed-point test, the loop, and the final Boolean suffix
tables.

**Not** charged here: compiling a machine and a word into the pushdown system and the target
automaton (`Pds.ofMachine` and `Bridge.targetAutomatonOf`) — the charged path takes the
system, the base automaton and the query stack as **inputs**, and `size` below measures
them. See [docs/projects/computability/pds-charged-cost.md](../../../../docs/projects/computability/pds-charged-cost.md)
for what a complexity-class statement would still need; **no EXPTIME membership is claimed**.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Cost

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Solver

universe u v w

variable {S : Type u} {Γ : Type v} {α : Type w}

/-- A value together with the charge paid to compute it. -/
structure Charged (α : Type u) where
  /-- The value computed. The erasure theorems identify it with the solver's own. -/
  value : α
  /-- The charge paid. -/
  cost : Nat
  deriving Repr

/-- Pay `n` more for a computation. -/
def Charged.tick (n : Nat) (c : Charged α) : Charged α := ⟨c.value, c.cost + n⟩

/-! ## Charged list primitives

One unit per cell visited and `cmp` per atom comparison. Each of these is the operation the
solver actually performs, with the same short-circuiting. -/

section Primitives

variable [DecidableEq S]

/-- Scan a list for an element, stopping at a hit. -/
def memC (cmp : Nat) (x : S) : List S → Charged Bool
  | [] => ⟨false, 1⟩
  | y :: l => if x = y then ⟨true, cmp + 1⟩ else (memC cmp x l).tick (cmp + 1)

/-- Equality of two obligation lists, elementwise, stopping at the first mismatch. -/
def eqListC (cmp : Nat) : List S → List S → Charged Bool
  | [], [] => ⟨true, 1⟩
  | [], _ :: _ => ⟨false, 1⟩
  | _ :: _, [] => ⟨false, 1⟩
  | x :: l, y :: m => if x = y then (eqListC cmp l m).tick (cmp + 1) else ⟨false, cmp + 1⟩

/-- Membership of an obligation list among a list of them: one list equality per candidate,
stopping at a hit. -/
def memSetsC (cmp : Nat) (T : List S) : List (List S) → Charged Bool
  | [] => ⟨false, 1⟩
  | U :: l =>
      let b := eqListC cmp T U
      if b.value then ⟨true, b.cost + 1⟩ else (memSetsC cmp T l).tick (b.cost + 1)

/-- Canonicalize an obligation list against the ambient state list: one membership scan of
the list per ambient state. -/
def canonC (cmp : Nat) (T : List S) : List S → Charged (List S)
  | [] => ⟨[], 1⟩
  | q :: rest =>
      let b := memC cmp q T
      let r := canonC cmp T rest
      ⟨if b.value then q :: r.value else r.value, b.cost + r.cost + 1⟩

/-- Deduplicate a list of obligation lists, keeping the last occurrence of each — the
behaviour of `List.dedup` — with every comparison charged. -/
def dedupC (cmp : Nat) : List (List S) → Charged (List (List S))
  | [] => ⟨[], 1⟩
  | T :: l =>
      let r := dedupC cmp l
      let b := memSetsC cmp T r.value
      ⟨if b.value then r.value else T :: r.value, r.cost + b.cost + 1⟩

end Primitives

/-! ## The charged fold

The incremental fold of the obligation table: one accumulator element against one option at
a time, appended, canonicalized, and deduplicated at every step. -/

section Fold

variable [DecidableEq S]

/-- The accumulator a fold starts from, with its canonicalization charged. -/
def joinStartC (cmp : Nat) (states : List S) : Charged (List (List S)) :=
  let c := canonC cmp ([] : List S) states
  ⟨[c.value], c.cost + 1⟩

/-- One accumulator element against every option: append and canonicalize each. -/
def crossC (cmp : Nat) (states : List S) (a : List S) :
    List (List S) → Charged (List (List S))
  | [] => ⟨[], 1⟩
  | o :: os =>
      let c := canonC cmp (a ++ o) states
      let r := crossC cmp states a os
      ⟨c.value :: r.value, c.cost + r.cost + (a.length + 1)⟩

/-- Every pairwise union of the accumulator with the options, before deduplication. -/
def flatCrossC (cmp : Nat) (states : List S) (opts : List (List S)) :
    List (List S) → Charged (List (List S))
  | [] => ⟨[], 1⟩
  | a :: acc =>
      let c := crossC cmp states a opts
      let r := flatCrossC cmp states opts acc
      ⟨c.value ++ r.value, c.cost + r.cost + (c.value.length + 1)⟩

/-- One fold step, charged. -/
def joinStepC (cmp : Nat) (states : List S) (acc opts : List (List S)) :
    Charged (List (List S)) :=
  let c := flatCrossC cmp states opts acc
  let d := dedupC cmp c.value
  ⟨d.value, c.cost + d.cost⟩

/-- The incremental fold, charged, with a **charged** evaluator for each item's options — so
the table lookups a fold performs are paid for. -/
def joinAllC (cmp : Nat) (states : List S) (optsC : α → Charged (List (List S))) :
    List α → List (List S) → Charged (List (List S))
  | [], acc => ⟨acc, 1⟩
  | a :: as, acc =>
      let o := optsC a
      let st := joinStepC cmp states acc o.value
      (joinAllC cmp states optsC as st.value).tick (o.cost + st.cost + 1)

end Fold

/-! ## The charged obligation table -/

section Table

variable [DecidableEq S] [DecidableEq Γ]

/-- A table lookup: one key comparison per entry. -/
def tableLookupC (cmp : Nat) (q : S) : Table S → Charged (List (List S))
  | [] => ⟨[], 1⟩
  | (p, Ts) :: rest =>
      if p = q then ⟨Ts, cmp + 1⟩ else (tableLookupC cmp q rest).tick (cmp + 1)

/-- Scan an edge list for the edges out of a state reading a letter: two atom comparisons
per edge, and no short cut, because every edge has to be looked at. -/
def edgesFromC (cmp : Nat) (q : S) (γ : Γ) : List (Edge S Γ) → Charged (List (Edge S Γ))
  | [] => ⟨[], 1⟩
  | e :: es =>
      let r := edgesFromC cmp q γ es
      ⟨if e.source == q && e.letter == γ then e :: r.value else r.value,
        r.cost + (cmp + cmp + 1)⟩

/-- One edge's fold against the previous suffix's table, for every edge of a list. -/
def edgeFoldsC (cmp : Nat) (states : List S) (tab : Table S) :
    List (Edge S Γ) → Charged (List (List S))
  | [] => ⟨[], 1⟩
  | e :: es =>
      let s := joinStartC cmp states
      let c := joinAllC cmp states (fun t => tableLookupC cmp t tab) e.targets s.value
      let r := edgeFoldsC cmp states tab es
      ⟨c.value ++ r.value, s.cost + c.cost + r.cost + (c.value.length + 1)⟩

/-- One table entry of a layer: the folds of every matching edge, deduplicated. -/
def layerEntryC (cmp : Nat) (states : List S) (A : Automaton S Γ) (tab : Table S) (γ : Γ)
    (q : S) : Charged (List (List S)) :=
  let es := edgesFromC cmp q γ A.edges
  let f := edgeFoldsC cmp states tab es.value
  let d := dedupC cmp f.value
  ⟨d.value, es.cost + f.cost + d.cost⟩

/-- One layer of the table, over a list of states. -/
def layerListC (cmp : Nat) (states : List S) (A : Automaton S Γ) (tab : Table S) (γ : Γ) :
    List S → Charged (Table S)
  | [] => ⟨[], 1⟩
  | q :: qs =>
      let c := layerEntryC cmp states A tab γ q
      let r := layerListC cmp states A tab γ qs
      ⟨(q, c.value) :: r.value, c.cost + r.cost + 1⟩

/-- The base table, over a list of states. -/
def baseTableListC (cmp : Nat) (states : List S) : List S → Charged (Table S)
  | [] => ⟨[], 1⟩
  | q :: qs =>
      let c := canonC cmp [q] states
      let r := baseTableListC cmp states qs
      ⟨(q, [c.value]) :: r.value, c.cost + r.cost + 1⟩

/-- The obligation tables of every suffix, right to left: the charged `leadTable`. -/
def leadTableC (cmp : Nat) (states : List S) (A : Automaton S Γ) :
    List Γ → Charged (Table S)
  | [] => baseTableListC cmp states states
  | γ :: w =>
      let r := leadTableC cmp states A w
      let l := layerListC cmp states A r.value γ states
      ⟨l.value, r.cost + l.cost⟩

/-- The charged `leadSetsDp`: build the tables for the word, then look the state up. The
table is rebuilt per call, exactly as the solver does. -/
def leadSetsDpC (cmp : Nat) (states : List S) (A : Automaton S Γ) (q : S) (w : List Γ) :
    Charged (List (List S)) :=
  let t := leadTableC cmp states A w
  let r := tableLookupC cmp q t.value
  ⟨r.value, t.cost + r.cost⟩

end Table

/-! ## The charged round -/

section Round

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- A rule's obligation sets: one replacement-word table per target, folded incrementally. -/
def ruleSetsC (cmp : Nat) (states : List (P ⊕ X)) (A : Automaton (P ⊕ X) Γ)
    (r : Rule P Γ) : Charged (List (List (P ⊕ X))) :=
  let s := joinStartC cmp states
  let c := joinAllC cmp states
    (fun tg => leadSetsDpC cmp states A (Sum.inl (Target.location tg)) (Target.push tg))
    r.targets s.value
  ⟨c.value, s.cost + c.cost⟩

/-- The candidate edges of one round, over a list of rules: one edge per obligation set. -/
def satCandidatesDpListC (cmp : Nat) (states : List (P ⊕ X)) (A : Automaton (P ⊕ X) Γ) :
    List (Rule P Γ) → Charged (List (Edge (P ⊕ X) Γ))
  | [] => ⟨[], 1⟩
  | r :: rs =>
      let c := ruleSetsC cmp states A r
      let edges := c.value.map fun T => (⟨Sum.inl r.source, r.pop, T⟩ : Edge (P ⊕ X) Γ)
      let rest := satCandidatesDpListC cmp states A rs
      ⟨edges ++ rest.value,
        c.cost + rest.cost + (c.value.length + 1) + (c.value.length + 1)⟩

/-- Equality of two edges: the source, the letter, and the obligation lists. -/
def eqEdgeC (cmp : Nat) (e e' : Edge (P ⊕ X) Γ) : Charged Bool :=
  if e.source = e'.source then
    if e.letter = e'.letter then (eqListC cmp e.targets e'.targets).tick (cmp + cmp)
    else ⟨false, cmp + cmp⟩
  else ⟨false, cmp⟩

/-- Membership of an edge in an edge list, stopping at a hit. -/
def memEdgesC (cmp : Nat) (e : Edge (P ⊕ X) Γ) :
    List (Edge (P ⊕ X) Γ) → Charged Bool
  | [] => ⟨false, 1⟩
  | e' :: es =>
      let b := eqEdgeC cmp e e'
      if b.value then ⟨true, b.cost + 1⟩ else (memEdgesC cmp e es).tick (b.cost + 1)

/-- The union of two edge lists, inserting one at a time as `List.union` does. -/
def unionC (cmp : Nat) (m : List (Edge (P ⊕ X) Γ)) :
    List (Edge (P ⊕ X) Γ) → Charged (List (Edge (P ⊕ X) Γ))
  | [] => ⟨m, 1⟩
  | e :: l =>
      let r := unionC cmp m l
      let b := memEdgesC cmp e r.value
      ⟨if b.value then r.value else e :: r.value, r.cost + b.cost + 1⟩

/-- One charged optimized round. -/
def satStepDpC (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ)
    (A : Automaton (P ⊕ X) Γ) : Charged (Automaton (P ⊕ X) Γ) :=
  let c := satCandidatesDpListC cmp states A s.rules
  let u := unionC cmp A.edges c.value
  ⟨{ A with edges := u.value }, c.cost + u.cost⟩

/-- The fixed-point test: every edge of the new automaton already present, stopping at the
first one that is not. -/
def allMemEdgesC (cmp : Nat) (m : List (Edge (P ⊕ X) Γ)) :
    List (Edge (P ⊕ X) Γ) → Charged Bool
  | [] => ⟨true, 1⟩
  | e :: l =>
      let b := memEdgesC cmp e m
      if b.value then (allMemEdgesC cmp m l).tick (b.cost + 1) else ⟨false, b.cost + 1⟩

/-- The charged `EdgesCovered`. -/
def edgesCoveredC (cmp : Nat) (A' A : Automaton (P ⊕ X) Γ) : Charged Bool :=
  allMemEdgesC cmp A.edges A'.edges

/-- The charged early-stop loop: one round per step, the round computed once and reused by
the test, stopping at the first round that adds nothing. -/
def saturateFixC (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ) :
    Automaton (P ⊕ X) Γ → Nat → Charged (Automaton (P ⊕ X) Γ)
  | A, 0 => ⟨A, 1⟩
  | A, n + 1 =>
      let st := satStepDpC cmp states s A
      let b := edgesCoveredC cmp st.value A
      if b.value then ⟨A, st.cost + b.cost + 1⟩
      else (saturateFixC cmp states s st.value n).tick (st.cost + b.cost + 1)

end Round

/-! ## The charged final membership -/

section Accept

variable [DecidableEq S] [DecidableEq Γ]

/-- A Boolean table lookup: one key comparison per entry. -/
def boolLookupC (cmp : Nat) (q : S) : BoolTable S → Charged Bool
  | [] => ⟨false, 1⟩
  | (p, b) :: rest => if p = q then ⟨b, cmp + 1⟩ else (boolLookupC cmp q rest).tick (cmp + 1)

/-- The base Boolean table: one scan of the final states per ambient state. -/
def acceptBaseListC (cmp : Nat) (A : Automaton S Γ) : List S → Charged (BoolTable S)
  | [] => ⟨[], 1⟩
  | q :: qs =>
      let b := memC cmp q A.final
      let r := acceptBaseListC cmp A qs
      ⟨(q, b.value) :: r.value, b.cost + r.cost + 1⟩

/-- Every obligation of an edge, looked up in the previous layer, stopping at a failure. -/
def allTargetsC (cmp : Nat) (tab : BoolTable S) : List S → Charged Bool
  | [] => ⟨true, 1⟩
  | t :: ts =>
      let b := boolLookupC cmp t tab
      if b.value then (allTargetsC cmp tab ts).tick (b.cost + 1) else ⟨false, b.cost + 1⟩

/-- Some matching edge whose obligations all hold, stopping at a hit. -/
def anyEdgeC (cmp : Nat) (tab : BoolTable S) :
    List (Edge S Γ) → Charged Bool
  | [] => ⟨false, 1⟩
  | e :: es =>
      let b := allTargetsC cmp tab e.targets
      if b.value then ⟨true, b.cost + 1⟩ else (anyEdgeC cmp tab es).tick (b.cost + 1)

/-- One Boolean layer, over a list of states. -/
def acceptLayerListC (cmp : Nat) (A : Automaton S Γ) (tab : BoolTable S) (γ : Γ) :
    List S → Charged (BoolTable S)
  | [] => ⟨[], 1⟩
  | q :: qs =>
      let es := edgesFromC cmp q γ A.edges
      let b := anyEdgeC cmp tab es.value
      let r := acceptLayerListC cmp A tab γ qs
      ⟨(q, b.value) :: r.value, es.cost + b.cost + r.cost + 1⟩

/-- The Boolean tables of every suffix of the query stack, right to left. -/
def acceptTableC (cmp : Nat) (states : List S) (A : Automaton S Γ) :
    List Γ → Charged (BoolTable S)
  | [] => acceptBaseListC cmp A states
  | γ :: w =>
      let r := acceptTableC cmp states A w
      let l := acceptLayerListC cmp A r.value γ states
      ⟨l.value, r.cost + l.cost⟩

/-- The charged tabulated acceptance check. -/
def acceptsCheckDpC (cmp : Nat) (states : List S) (A : Automaton S Γ) (q : S)
    (w : List Γ) : Charged Bool :=
  let t := acceptTableC cmp states A w
  let b := boolLookupC cmp q t.value
  ⟨b.value, t.cost + b.cost⟩

end Accept

/-! ## The whole charged path -/

section Whole

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **The charged solver path**: the early-stop loop, then the tabulated acceptance check at
the query configuration. `Thms.erase_solveAndCheckC` proves its value is the fast solver's
own decision. -/
def solveAndCheckC (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (fuel : Nat) (q : P ⊕ X) (stack : List Γ) : Charged Bool :=
  let sol := saturateFixC cmp states s A₀ fuel
  let b := acceptsCheckDpC cmp states sol.value q stack
  ⟨b.value, sol.cost + b.cost⟩

end Whole

/-! ## The size parameter

One number for the input of the charged path: the ambient states and letters, the whole
syntax of the system (one per rule, one per target, one per letter of a replacement word),
the base automaton (one per edge, one per obligation, one per final state) and the query
stack. The charge bounds are stated in the individual quantities and collapsed into this
one. -/

section Size

variable {P : Type u} {X : Type u}

/-- The syntactic size of a rule: itself, its targets and their replacement words. -/
def ruleSize (r : Rule P Γ) : Nat :=
  1 + (r.targets.map fun tg => 1 + tg.push.length).sum

/-- The syntactic size of a system. -/
def systemSize (s : System P Γ) : Nat := 1 + (s.rules.map ruleSize).sum

/-- The size of an automaton: its edges with their obligations, and its final states. -/
def automatonSize (A : Automaton S Γ) : Nat :=
  1 + (A.edges.map fun e => 1 + e.targets.length).sum + A.final.length

/-- **The size parameter** of a charged run. -/
def size (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) : Nat :=
  states.length + letters.length + systemSize s + automatonSize A₀ + stack.length

/-- **The budget** a charge bound is stated against: the size parameter together with the
one exponential the solver's own cardinality bound allows — there are at most
`2 ^ |states|` canonical obligation sets, so that many edges per source and letter, and that
many fold accumulator entries. Every bound below is a fixed power of this. -/
def budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) : Nat :=
  size states letters s A₀ stack + 2 ^ states.length + fuel + 2

end Size

end Silmaril.Computability.Pds.Cost
