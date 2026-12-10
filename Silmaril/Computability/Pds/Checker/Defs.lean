module

public import Silmaril.Computability.Pds.Encode.Thms

/-!
# The encoded checker: charged decoding, charged validation, and a reachability language

[The encoded input topic](../Encode/Defs.lean) encodes the solver's query into a finite
alphabet and bounds the **solver core's** charge by the encoded length, with the decoder and
the validity check running uncharged. This module charges them, in the same list-cell and
atom-comparison model as [the charged cost model](../Cost/Defs.lean), and strengthens the
validation until the accepted strings are an actual reachability language.

## Charged decoding

Every decoder of [`Encode`](../Encode/Defs.lean) has a charged counterpart here that
recurses in the same shape and pays **one unit per token examined**. The erasure theorems
(`Thms.decQueryC_value` and friends) identify each one's value with the uncharged decoder,
and the charge bounds are **polynomial in the total token length for every input** — a
success, a long truncated unary prefix, a length field that overshoots, a nested list that
runs out of tokens. Two facts make that work:

* a unary length field is itself written in unary, so the count it yields is **below the
  input length** (`Encode.decNat_sound`), hence a list loop runs at most that many times;
* a decoder's remainder is a suffix of its input, so the lengths that bound the per-step
  charge never grow (`Thms.decNatC_rest_le` and friends).

## Charged validation

`validC` charges the scans and the **rebuilding** the checks do: a membership scan per
lookup, and an actual `Cost.canonC` recomputation of each edge's canonical obligation list,
compared with `Cost.eqListC`. It **rejects early** — the first failing check stops the scan —
and it never enumerates `Saturation.candidateEdges`, whose size is exponential; the
candidate-edge hypothesis comes from canonicality, as in `Encode`.

## A reachability language

`valid` is a strictly stronger check than `Encode.Query.wellFormed`: besides that
one's conditions it requires

* no edge obligation to be a control root (`Saturation.NoRootTargets`),
* every final state, every rule target's root, and the queried state to be among the
  declared states,
* the queried state to be a control root (`Sum.inl`).

Those are exactly the side conditions the solver's `iff` needs, and taking the target set to
be the automaton's **own** `Saturation.configSet` makes its denotation hypotheses hold by
definition. So `Thms.decideEncodedReach_eq_true_iff` reads: the checker accepts a string
exactly when the string is a valid encoding and the encoded system **does reach** the
encoded automaton's configuration set from the queried configuration. Malformed or invalid
strings are rejected.

**`Encode.decideEncoded` is unchanged and keeps its own semantics**: it checks only
`Encode.Query.wellFormed` and answers with the solver's Boolean, with no reachability claim.
The two are separate definitions, deliberately.

## What is still uncharged

The fuel. `Query.fuel` is `Solver.fixFuel`, which multiplies `2 ^ |states|`; that numeral's
construction and the arithmetic on it are **not** charged here, and neither is the `Charged`
bookkeeping itself or the structure allocation. See
[docs/projects/computability/pds-encoded-checker.md](../../../../docs/projects/computability/pds-encoded-checker.md);
**no `Complexity.EXPTIME` membership is claimed** anywhere, with or without a machine.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Checker

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost
open Silmaril.Computability.Pds.Encode

universe u

variable {α : Type u}

/-! ## Charged decoding

One unit per token examined. Each decoder stops at the first token that cannot continue, so
a malformed string is paid for exactly as far as it was read. -/

/-- A unary number, charged. A run of ticks with no terminator is scanned to the end and
rejected, at one unit per tick. -/
def decNatC : List Tok → Charged (Option (Nat × List Tok))
  | [] => ⟨none, 1⟩
  | .u :: ts =>
      let r := decNatC ts
      ⟨r.value.map fun p => (p.1 + 1, p.2), r.cost + 1⟩
  | .s :: ts => ⟨some (0, ts), 1⟩
  | .l :: _ => ⟨none, 1⟩
  | .r :: _ => ⟨none, 1⟩

/-- A tagged state index, charged. -/
def decStateC : List Tok → Charged (Option ((Nat ⊕ Nat) × List Tok))
  | [] => ⟨none, 1⟩
  | .u :: _ => ⟨none, 1⟩
  | .s :: _ => ⟨none, 1⟩
  | .l :: ts =>
      let r := decNatC ts
      ⟨r.value.map fun p => (Sum.inl p.1, p.2), r.cost + 1⟩
  | .r :: ts =>
      let r := decNatC ts
      ⟨r.value.map fun p => (Sum.inr p.1, p.2), r.cost + 1⟩

/-- Exactly `n` elements, charged, stopping at the first element that fails. -/
def decCountC (d : List Tok → Charged (Option (α × List Tok))) :
    Nat → List Tok → Charged (Option (List α × List Tok))
  | 0, ts => ⟨some ([], ts), 1⟩
  | n + 1, ts =>
      let r := d ts
      match r.value with
      | none => ⟨none, r.cost + 1⟩
      | some (a, ts') =>
          let rs := decCountC d n ts'
          match rs.value with
          | none => ⟨none, r.cost + rs.cost + 1⟩
          | some (as, ts'') => ⟨some (a :: as, ts''), r.cost + rs.cost + 1⟩

/-- A length-prefixed list, charged. The prefix is unary, so the count is below the input
length and the loop below cannot be made to run longer than the string. -/
def decListWithC (d : List Tok → Charged (Option (α × List Tok))) (ts : List Tok) :
    Charged (Option (List α × List Tok)) :=
  let r := decNatC ts
  match r.value with
  | none => ⟨none, r.cost⟩
  | some (n, ts') =>
      let rs := decCountC d n ts'
      ⟨rs.value, r.cost + rs.cost⟩

/-- A rule target, charged. -/
def decTargetC (ts : List Tok) : Charged (Option (Target Nat Nat × List Tok)) :=
  let r := decNatC ts
  match r.value with
  | none => ⟨none, r.cost⟩
  | some (loc, ts') =>
      let rs := decListWithC decNatC ts'
      match rs.value with
      | none => ⟨none, r.cost + rs.cost⟩
      | some (push, ts'') => ⟨some (⟨loc, push⟩, ts''), r.cost + rs.cost⟩

/-- A rule, charged. -/
def decRuleC (ts : List Tok) : Charged (Option (Rule Nat Nat × List Tok)) :=
  let r1 := decNatC ts
  match r1.value with
  | none => ⟨none, r1.cost⟩
  | some (src, ts₁) =>
      let r2 := decNatC ts₁
      match r2.value with
      | none => ⟨none, r1.cost + r2.cost⟩
      | some (pop, ts₂) =>
          let r3 := decListWithC decTargetC ts₂
          match r3.value with
          | none => ⟨none, r1.cost + r2.cost + r3.cost⟩
          | some (targets, ts₃) =>
              ⟨some (⟨src, pop, targets⟩, ts₃), r1.cost + r2.cost + r3.cost⟩

/-- An automaton edge, charged. -/
def decEdgeC (ts : List Tok) : Charged (Option (Edge (Nat ⊕ Nat) Nat × List Tok)) :=
  let r1 := decStateC ts
  match r1.value with
  | none => ⟨none, r1.cost⟩
  | some (src, ts₁) =>
      let r2 := decNatC ts₁
      match r2.value with
      | none => ⟨none, r1.cost + r2.cost⟩
      | some (letter, ts₂) =>
          let r3 := decListWithC decStateC ts₂
          match r3.value with
          | none => ⟨none, r1.cost + r2.cost + r3.cost⟩
          | some (targets, ts₃) =>
              ⟨some (⟨src, letter, targets⟩, ts₃), r1.cost + r2.cost + r3.cost⟩

/-- The whole query, charged, consuming the string exactly. -/
def decQueryC (ts : List Tok) : Charged (Option Query) :=
  let r1 := decListWithC decStateC ts
  match r1.value with
  | none => ⟨none, r1.cost⟩
  | some (states, ts₁) =>
      let r2 := decListWithC decNatC ts₁
      match r2.value with
      | none => ⟨none, r1.cost + r2.cost⟩
      | some (letters, ts₂) =>
          let r3 := decListWithC decRuleC ts₂
          match r3.value with
          | none => ⟨none, r1.cost + r2.cost + r3.cost⟩
          | some (rules, ts₃) =>
              let r4 := decListWithC decEdgeC ts₃
              match r4.value with
              | none => ⟨none, r1.cost + r2.cost + r3.cost + r4.cost⟩
              | some (edges, ts₄) =>
                  let r5 := decListWithC decStateC ts₄
                  match r5.value with
                  | none => ⟨none, r1.cost + r2.cost + r3.cost + r4.cost + r5.cost⟩
                  | some (final, ts₅) =>
                      let r6 := decStateC ts₅
                      match r6.value with
                      | none =>
                          ⟨none, r1.cost + r2.cost + r3.cost + r4.cost + r5.cost + r6.cost⟩
                      | some (queryState, ts₆) =>
                          let r7 := decListWithC decNatC ts₆
                          let total := r1.cost + r2.cost + r3.cost + r4.cost + r5.cost +
                            r6.cost + r7.cost + 1
                          match r7.value with
                          | none => ⟨none, total⟩
                          | some (stack, ts₇) =>
                              if ts₇ = [] then
                                ⟨some ⟨states, letters, rules, edges, final, queryState,
                                  stack⟩, total⟩
                              else ⟨none, total⟩

/-! ## The strengthened validation

Everything `Encode.Query.wellFormed` checks, plus the side conditions the solver's `iff`
needs. `Encode.Query.wellFormed` and `Encode.decideEncoded` keep their own, weaker meaning;
these are separate definitions. -/

/-- Every obligation of an edge is an auxiliary state, not a control root: the decidable
form of `Saturation.NoRootTargets` for one edge. -/
def edgeNoRoot (e : Edge (Nat ⊕ Nat) Nat) : Bool :=
  e.targets.all fun t => t.isRight

/-- One edge's conditions: drawn from the declared states and letters, with a canonical
obligation list, and no obligation a control root. -/
def edgeOk (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (e : Edge (Nat ⊕ Nat) Nat) : Bool :=
  decide (e.source ∈ states) && decide (e.letter ∈ letters) &&
    decide (e.targets = canon states e.targets) && edgeNoRoot e

/-- One rule's conditions: its source and popped symbol declared, and every target's root
among the declared states. -/
def ruleOk (states : List (Nat ⊕ Nat)) (letters : List Nat) (r : Rule Nat Nat) : Bool :=
  decide ((Sum.inl r.source : Nat ⊕ Nat) ∈ states) && decide (r.pop ∈ letters) &&
    r.targets.all fun tg => decide ((Sum.inl tg.location : Nat ⊕ Nat) ∈ states)

/-- **The validity check.** Strictly stronger than `Encode.Query.wellFormed`. -/
def valid (q : Query) : Bool :=
  decide q.edges.Nodup && q.edges.all (edgeOk q.states q.letters) &&
    q.final.all (fun x => decide (x ∈ q.states)) &&
      q.rules.all (ruleOk q.states q.letters) &&
        q.queryState.isLeft && decide (q.queryState ∈ q.states)

/-- The queried control location, when the queried state is a control root. -/
def queryLoc (q : Query) : Nat :=
  match q.queryState with
  | Sum.inl p => p
  | Sum.inr _ => 0

/-- The configuration the query asks about. -/
def queryConfig (q : Query) : Pds.Config Nat Nat := ⟨queryLoc q, q.stack⟩

/-! ## Charged validation

The scans and the rebuilding, charged in the model of [the cost topic](../Cost/Defs.lean),
rejecting at the first failure. -/

/-- Every state of a list is auxiliary, charged: one tag test each, stopping at the first
control root. -/
def allRightC : List (Nat ⊕ Nat) → Charged Bool
  | [] => ⟨true, 1⟩
  | t :: rest => if t.isRight then (allRightC rest).tick 1 else ⟨false, 1⟩

/-- All obligations auxiliary, charged. -/
def edgeNoRootC (e : Edge (Nat ⊕ Nat) Nat) : Charged Bool := allRightC e.targets

/-- Deduplication of the edge list, charged with the edge equalities it performs. -/
def nodupEdgesC (cmp : Nat) : List (Edge (Nat ⊕ Nat) Nat) → Charged Bool
  | [] => ⟨true, 1⟩
  | e :: es =>
      let b := memEdgesC cmp e es
      if b.value then ⟨false, b.cost + 1⟩
      else
        let r := nodupEdgesC cmp es
        ⟨r.value, b.cost + r.cost + 1⟩

/-- One edge's checks, charged: two membership scans, a **rebuild** of the canonical
obligation list and a comparison with it, and the obligation tags. -/
def edgeChecksC (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (e : Edge (Nat ⊕ Nat) Nat) : Charged Bool :=
  let b1 := memC cmp e.source states
  if !b1.value then ⟨false, b1.cost⟩
  else
    let b2 := memC cmp e.letter letters
    if !b2.value then ⟨false, b1.cost + b2.cost⟩
    else
      let c := canonC cmp e.targets states
      let b3 := eqListC cmp e.targets c.value
      if !b3.value then ⟨false, b1.cost + b2.cost + c.cost + b3.cost⟩
      else
        let b4 := edgeNoRootC e
        ⟨b4.value, b1.cost + b2.cost + c.cost + b3.cost + b4.cost⟩

/-- The edge list's checks, charged, stopping at the first bad edge. -/
def edgesChecksC (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat) :
    List (Edge (Nat ⊕ Nat) Nat) → Charged Bool
  | [] => ⟨true, 1⟩
  | e :: es =>
      let b := edgeChecksC cmp states letters e
      if b.value then (edgesChecksC cmp states letters es).tick (b.cost + 1)
      else ⟨false, b.cost + 1⟩

/-- A list of states checked for membership, charged, stopping at the first failure. -/
def allMemC (cmp : Nat) (states : List (Nat ⊕ Nat)) :
    List (Nat ⊕ Nat) → Charged Bool
  | [] => ⟨true, 1⟩
  | x :: xs =>
      let b := memC cmp x states
      if b.value then (allMemC cmp states xs).tick (b.cost + 1) else ⟨false, b.cost + 1⟩

/-- One rule's checks, charged. -/
def ruleChecksC (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (r : Rule Nat Nat) : Charged Bool :=
  let b1 := memC cmp (Sum.inl r.source : Nat ⊕ Nat) states
  if !b1.value then ⟨false, b1.cost⟩
  else
    let b2 := memC cmp r.pop letters
    if !b2.value then ⟨false, b1.cost + b2.cost⟩
    else
      let b3 := allMemC cmp states (r.targets.map fun tg => Sum.inl tg.location)
      ⟨b3.value, b1.cost + b2.cost + b3.cost + (r.targets.length + 1)⟩

/-- The rule list's checks, charged, stopping at the first bad rule. -/
def rulesChecksC (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat) :
    List (Rule Nat Nat) → Charged Bool
  | [] => ⟨true, 1⟩
  | r :: rs =>
      let b := ruleChecksC cmp states letters r
      if b.value then (rulesChecksC cmp states letters rs).tick (b.cost + 1)
      else ⟨false, b.cost + 1⟩

/-- **The charge of validating**: the scans and rebuilds the checks perform, stopping at
the first failing check — so an invalid query is paid for only as far as it was examined.
Each summand is the charge of the corresponding charged check, whose value is the
corresponding conjunct of `valid` (`Thms.nodupEdgesC_value` and friends). -/
def validCost (cmp : Nat) (q : Query) : Nat :=
  let b1 := nodupEdgesC cmp q.edges
  if !b1.value then b1.cost
  else
    let b2 := edgesChecksC cmp q.states q.letters q.edges
    if !b2.value then b1.cost + b2.cost
    else
      let b3 := allMemC cmp q.states q.final
      if !b3.value then b1.cost + b2.cost + b3.cost
      else
        let b4 := rulesChecksC cmp q.states q.letters q.rules
        if !b4.value then b1.cost + b2.cost + b3.cost + b4.cost
        else
          b1.cost + b2.cost + b3.cost + b4.cost
            + (memC cmp q.queryState q.states).cost + 1

/-- **The charged validity check**: the decision is `valid`, and the charge is what the
checks actually scanned. -/
def validC (cmp : Nat) (q : Query) : Charged Bool := ⟨valid q, validCost cmp q⟩

/-! ## The whole checker -/

/-- **The encoded checker**, charged end to end: decode, validate, then run the fast solver
at the fuel its early-stop loop provably never exhausts. A string that does not decode, or
decodes to an invalid query, is rejected — and the solver is not run. -/
def checkReachC (cmp : Nat) (ts : List Tok) : Charged Bool :=
  let d := decQueryC ts
  match d.value with
  | none => ⟨false, d.cost⟩
  | some q =>
      let v := validC cmp q
      if !v.value then ⟨false, d.cost + v.cost⟩
      else
        let s := solveAndCheckC cmp q.states q.system q.automaton q.fuel q.queryState q.stack
        ⟨s.value, d.cost + v.cost + s.cost⟩

/-- The checker's answer. -/
def decideEncodedReach (ts : List Tok) : Bool := (checkReachC 1 ts).value

/-- The checker's total charge: decoding, validation and the solver core. -/
def encodedChargeTotal (cmp : Nat) (ts : List Tok) : Nat := (checkReachC cmp ts).cost

end Silmaril.Computability.Pds.Checker
