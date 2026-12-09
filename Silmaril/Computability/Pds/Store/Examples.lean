module

public import Silmaril.Computability.Pds.Store.Thms

/-!
# The work store, run

The kernel runs the real `Turing.TM2` step function on the store machine, with the records a
**saturation round actually derives**: `Saturation.satCandidates` of a small pushdown system,
encoded with `Encode.encEdge` and pushed onto the candidate stack.

What the runs show, by computation rather than by assertion: a lookup leaves the store and the
key exactly as it found them; an append-if-absent changes the store and the **next** operation
reads the changed one — so the candidate list `[e, e]` leaves **one** record, not two; and the
table the loop ends with has exactly the members `Saturation.satStep` prescribes, while
differing from it as a *list*, which is why the simulation theorem is stated member for member.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace Silmaril.Computability.Pds.Store.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## A round's own candidates -/

/-- One control root and one auxiliary state. -/
def states : List (Nat ⊕ Nat) := [Sum.inl 1, Sum.inr 0]

/-- Two rules at the same source and popped symbol: one with no branches, one branching back
to the source. -/
def sys : System Nat Nat := ⟨[⟨1, 0, []⟩, ⟨1, 0, [⟨1, []⟩]⟩]⟩

/-- The automaton the round starts from: no edges, the auxiliary state final. -/
def A0 : Automaton (Nat ⊕ Nat) Nat := { edges := [], final := [Sum.inr 0] }

/-- The edge the first rule derives: the vacuous obligation. -/
def e1 : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, []⟩

/-- And the second: one obligation, canonicalized against the declared states. -/
def e2 : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, [Sum.inl 1]⟩

/-- **These are the round's candidates** — not hand-written strings. -/
example : satCandidates states sys A0 = [e1, e2] := by decide

example : (encEdge e1).length = 5 := by decide

example : (encEdge e2).length = 9 := by decide

/-- Every record here is at most twelve tokens, which is the width the loop's bound takes. -/
example : (satCandidates states sys A0).all (fun x => decide ((encEdge x).length ≤ 12))
    = true := by decide

/-! ## What the machine is asked to run -/

/-- The loop's entry: the table on `str`, the candidates on `cand`, every backup stack empty. -/
def loopStart (cs es : List (Edge (Nat ⊕ Nat) Nat)) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .loop wStart (wsk [] [] (edgeStore es) [] (edgeStore cs) [])

/-- A lookup's entry: the key on `key`, the table on `str`. -/
def findStart (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    TM2.Cfg wAlph WLbl WSt :=
  wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] [] [])

/-- What we observe after `k` transitions: whether the machine has halted, the table, and what
is left of the candidates. -/
def obs (c0 : TM2.Cfg wAlph WLbl WSt) (k : Nat) :
    Option (Bool × List WSym × List WSym) :=
  (runSteps wProgram k c0).map fun c => (c.l.isNone, c.stk WStk.str, c.stk WStk.cand)

/-- And after a lookup: the label it is at, the answer, and whether the key and the table are
intact. -/
def obsFind (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) (k : Nat) :
    Option (Option WLbl × Bool × Bool × Bool) :=
  (runSteps wProgram k (findStart e es)).map fun c =>
    (c.l, c.var.hit, c.stk WStk.key == edgeKey e, c.stk WStk.str == edgeStore es)

/-! ## The lookup leaves the table alone

Twenty-five transitions to the verdict on a one-record table, with the key and the record back
where they were. -/

example : obsFind e1 [e1] 25 = some (some .ans, true, true, true) := by decide

example : obsFind e1 [] 5 = some (some .ans, false, true, true) := by decide

/-- Two records, neither of them the key (nine and four tokens): the scan reads both and
restores both. -/
example : obsFind e1 [e2, ⟨Sum.inr 0, 0, []⟩] 58 = some (some .ans, false, true, true) := by
  decide

/-- The bound is explicit, and it holds. -/
example : findBound (edgeStore [e1]).length (encEdge e1).length 1 = 53 := by decide

/-! ## The append changes the table, and the next operation reads it

The round's two candidates, inserted into an empty table: a hundred and twenty-two
transitions, and the table the machine halts with is `insertAll`'s. -/

example : obs (loopStart (satCandidates states sys A0) A0.edges) 122
    = some (true, edgeStore (insertAll (satCandidates states sys A0) A0.edges), []) := by
  decide

example : (edgeStore (insertAll (satCandidates states sys A0) A0.edges)).length = 16 := by
  decide

/-- **Duplicate suppression.** The candidate list `[e1, e1]` leaves **one** record: the second
iteration looks the record up in the table the first iteration appended it to, and finds it. -/
example : obs (loopStart [e1, e1] []) 84 = some (true, edgeStore [e1], []) := by decide

example : insertAll [e1, e1] ([] : List (Edge (Nat ⊕ Nat) Nat)) = [e1] := by decide

example : (edgeStore [e1]).length = 6 := by decide

/-- A candidate already in the table leaves it untouched, in forty-seven transitions. -/
example : obs (loopStart [e1] [e1]) 47 = some (true, edgeStore [e1], []) := by decide

/-- The loop's bound, at width twelve, one table record and two candidates. -/
example : unionBound 12 1 2 = 741 := by decide

/-! ## The table is the round's edge set

Member for member — and **not** as a list: the loop inserts the candidates in the order it pops
them, which is the reverse of `List.union`'s. That is exactly why the simulation theorem is
stated through membership, which is all `Automaton.Accepts` depends on. -/

example : (insertAll (satCandidates states sys A0) A0.edges).all
    (fun x => decide (x ∈ (satStep states sys A0).edges)) = true := by decide

example : (satStep states sys A0).edges.all
    (fun x => decide (x ∈ insertAll (satCandidates states sys A0) A0.edges)) = true := by
  decide

example : insertAll (satCandidates states sys A0) A0.edges ≠ (satStep states sys A0).edges := by
  decide

/-- The table stays duplicate-free. -/
example : (insertAll (satCandidates states sys A0) A0.edges).Nodup := by decide

/-! ## Nothing here is a unary tally

A record is a token string whose length is polynomial in the query — the store's **length** is
what a saturation grows, never the height of a counter. -/

example : (edgeStore (satCandidates states sys A0)).length = 16 := by decide

example : (edgeKey e2).length = 9 := by decide


/-! ## Generating a round's candidates from a frozen table

The expensive half of a saturation round is reading the table. Here the machine reads a
four-record table once and emits the candidates a one-target, one-letter rule proposes —
nondeterministically **two** of them, because two stored edges read the same letter from the same
state with different obligations — while the records that do not match are passed over and the
table is put back exactly. -/

/-- Three declared states, one control root. -/
def gstates : List (Nat ⊕ Nat) := [Sum.inl 1, Sum.inr 0, Sum.inr 1]

/-- The same source and letter, different obligations: the two choices a lead set has. -/
def eA : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, [Sum.inr 0]⟩

def eB : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 0, [Sum.inr 1]⟩

/-- A different source — passed over. -/
def eC : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inr 0, 0, []⟩

/-- The same source, a different letter — also passed over. -/
def eD : Edge (Nat ⊕ Nat) Nat := ⟨Sum.inl 1, 1, [Sum.inr 0]⟩

/-- The table the round starts from. -/
def gA0 : Automaton (Nat ⊕ Nat) Nat := { edges := [eA, eB, eC, eD], final := [Sum.inr 0] }

/-- A rule with one target whose replacement word is one letter: `⟨2, 3⟩ ↪ ⟨1, [0]⟩`. -/
def grule : Rule Nat Nat := ⟨2, 3, [⟨1, [0]⟩]⟩

/-- The head the scan matches, and the head it writes. -/
def gk : List Tok := edgeHead (Sum.inl 1) 0

def gp : List Tok := edgeHead (Sum.inl 2) 3

/-- **What the machine generates is the round's candidate list.** Computed, not asserted. -/
example : genEdges (Sum.inl 1) 0 2 3 gA0.edges = satCandidates gstates ⟨[grule]⟩ gA0 := by decide

example : satCandidates gstates ⟨[grule]⟩ gA0
    = [⟨Sum.inl 2, 3, [Sum.inr 0]⟩, ⟨Sum.inl 2, 3, [Sum.inr 1]⟩] := by decide

/-- The stored obligation lists are canonical, which is the hypothesis `Thms.round_edges`
needs — and what the validator decides. -/
example : gA0.edges.all (fun e => decide (e.targets = Saturation.canon gstates e.targets))
    = true := by decide

/-- Every record here is at most twelve tokens, and so are the two heads. -/
example : (gA0.edges.map (fun e => (encEdge e).length), gk.length, gp.length)
    = ([8, 9, 4, 9], 4, 8) := by decide

/-! ### The generation step

A hundred and fifty-four transitions: four records read, two matched and reheaded, the table
back where it was. -/

/-- The scan's entry: the head on the key, the frozen table on the store, the new head on its
own stack. -/
def genEntry (kk pp : List Tok) (es : List (Edge (Nat ⊕ Nat) Nat)) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .gcmp wStart (wska (keySyms kk) [] (edgeStore es) [] [] [] [] [] (keySyms pp).reverse [])

/-- What we observe: the label, the generated records, the table, and the head. -/
def gobs (c0 : TM2.Cfg wAlph WLbl WSt) (kk : List Tok) (es : List (Edge (Nat ⊕ Nat) Nat))
    (n : Nat) : Option (Option WLbl × List WSym × Bool × Bool) :=
  (runSteps wProgram n c0).map fun c =>
    (c.l, c.stk WStk.out, c.stk WStk.str == edgeStore es, c.stk WStk.key == keySyms kk)

example : gobs (genEntry gk gp gA0.edges) gk gA0.edges 154
    = some (some .gmv, edgeStore (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse, true, true) := by
  decide

/-- The generated records are the two candidates, nineteen and eight symbols' worth. -/
example : (edgeStore (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse).length = 27 := by decide

/-- **The dead case**: a head no record carries. Ninety-seven transitions, nothing generated,
the table intact. -/
example : gobs (genEntry (edgeHead (Sum.inl 9) 0) gp gA0.edges) (edgeHead (Sum.inl 9) 0)
      gA0.edges 97 = some (some .gmv, [], true, true) := by decide

example : genEdges (Sum.inl 9) 0 2 3 gA0.edges = [] := by decide

/-- **The empty table**: five transitions, and the scan is over. -/
example : gobs (genEntry gk gp []) gk [] 5 = some (some .gmv, [], true, true) := by decide

/-- The bound is explicit, and it holds with room. -/
example : genBound 12 gk.length gp.length gA0.edges.length = 381 := by decide

/-! ### The whole round

Generation, the handover, and the candidate loop: the table the machine halts with is the old
table with the round's candidates inserted. -/

/-- What we observe at a halt: the table. -/
def robs (c0 : TM2.Cfg wAlph WLbl WSt) (n : Nat) : Option (Bool × List WSym) :=
  (runSteps wProgram n c0).map fun c => (c.l.isNone, c.stk WStk.str)

example : robs (genEntry gk gp gA0.edges) 710
    = some (true, edgeStore (insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse
      gA0.edges)) := by decide

/-- Six records: the four it started with and the two it derived. -/
example : (insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse gA0.edges).length = 6 := by
  decide

/-- **And that table is the round's**, member for member. -/
example : (insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse gA0.edges).all
    (fun x => decide (x ∈ (Saturation.satStep gstates ⟨[grule]⟩ gA0).edges)) = true := by decide

example : (Saturation.satStep gstates ⟨[grule]⟩ gA0).edges.all
    (fun x => decide (x ∈ insertAll (genEdges (Sum.inl 1) 0 2 3 gA0.edges).reverse gA0.edges))
    = true := by decide

/-- **Duplicate suppression after generation**: a table that already contains the candidate the
round derives from it grows by nothing. -/
example : robs (genEntry gk gp [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩]) 265
    = some (true, edgeStore [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩]) := by decide

example : insertAll (genEdges (Sum.inl 1) 0 2 3 [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩]).reverse
      [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩] = [eA, ⟨Sum.inl 2, 3, [Sum.inr 0]⟩] := by decide

/-- **The dead round**: nothing generated, nothing inserted. -/
example : robs (genEntry (edgeHead (Sum.inl 9) 0) gp gA0.edges) 124
    = some (true, edgeStore gA0.edges) := by decide

/-- And the empty round. -/
example : robs (genEntry gk gp []) 24 = some (true, []) := by decide

example : roundBound 12 gk.length gp.length gA0.edges.length = 5880 := by decide


/-! ## The canonical join of two stores of alternatives

The step a rule's targets and a suffix layer are both folded with. Three declarations, so an
alternative is a three-bit mask; the union is the bitwise or; and `insert` deduplicates the
results, which is what keeps a fold's accumulator inside `2 ^ 3`. -/

/-- Three declarations: one control root and two auxiliary states. -/
def jstates : List (Nat ⊕ Nat) := [Sum.inl 1, Sum.inr 0, Sum.inr 1]

def S0 : List (Nat ⊕ Nat) := [Sum.inr 0]

def S1 : List (Nat ⊕ Nat) := [Sum.inr 1]

def S01 : List (Nat ⊕ Nat) := [Sum.inr 0, Sum.inr 1]

/-- A mask has one bit per declaration, duplicates included. -/
example : maskFor jstates S0 = [false, true, false] := by decide

example : maskFor jstates S01 = [false, true, true] := by decide

/-- And the or of two masks is the mask of the union. -/
example : orMask (maskFor jstates S0) (maskFor jstates S1) = maskFor jstates S01 := by decide

example : maskOf jstates (maskFor jstates S01) = Saturation.canon jstates S01 := by decide

/-- The join's entry: the two stores of alternatives, an empty accumulator, nothing else. -/
def jentry (as bs : List (List (Nat ⊕ Nat))) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .jo1 wStart (wska [] [] [] [] [] []
    (storeSyms ((as.map (maskFor jstates)).map maskToks)) []
    (storeSyms ((bs.map (maskFor jstates)).map maskToks)) [])

/-- What we observe at a halt: the accumulator, and whether **every** other stack came back
empty — the frame the next operation needs. -/
def jobs (c0 : TM2.Cfg wAlph WLbl WSt) (n : Nat) : Option (Bool × List WSym × Bool) :=
  (runSteps wProgram n c0).map fun c =>
    (c.l.isNone, c.stk WStk.str,
      c.stk WStk.cand == [] && c.stk WStk.out == [] && c.stk WStk.npre == []
        && c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.obk == []
        && c.stk WStk.pbk == [] && c.stk WStk.sbk == [] && c.stk WStk.cbk == [])

/-- What the machine should leave: the pairs, deduplicated. -/
def jresult (as bs : List (List (Nat ⊕ Nat))) : List (List Tok) :=
  insertAllRec
    ((joinPairs (as.map (maskFor jstates)) (bs.map (maskFor jstates))).reverse.map maskToks) []

/-! ### Overlapping and disjoint alternatives -/

/-- `{r₀, r₁} ∪ {r₀}` — the overlap is absorbed. Seventy transitions, one record. -/
example : jobs (jentry [S01] [S0]) 70 = some (true, storeSyms (jresult [S01] [S0]), true) := by
  decide

example : Obligation.joinStep jstates [S01] [S0] = [S01] := by decide

/-- `{r₀} ∪ {r₁}`, disjoint: the same union, the same count. -/
example : jobs (jentry [S0] [S1]) 70 = some (true, storeSyms (jresult [S0] [S1]), true) := by
  decide

example : Obligation.joinStep jstates [S0] [S1] = [S01] := by decide

/-! ### Duplicate outputs

Two **different** pairs with the same union: the second insert finds the record the first one
appended, and the accumulator keeps one. -/

example : Obligation.joinStep jstates [S0, S01] [S1] = [S01] := by decide

example : jobs (jentry [S0, S01] [S1]) 134
    = some (true, storeSyms (jresult [S0, S01] [S1]), true) := by decide

/-- One record, four symbols: three bits and a separator. -/
example : (storeSyms (jresult [S0, S01] [S1])).length = 4 := by decide

example : (jresult [S0, S01] [S1]).length = 1 := by decide

/-! ### No alternatives, and the one empty alternative

An empty store of alternatives gives **no** pairs; a store holding the single empty obligation
set gives the other store back — which is what `Obligation.joinStart` is for. -/

example : Obligation.joinStep jstates [S0] [] = [] := by decide

example : jobs (jentry [S0] []) 19 = some (true, [], true) := by decide

example : Obligation.joinStep jstates [S0, S1] [[]] = [S0, S1] := by decide

example : jobs (jentry [S0, S1] [[]]) 147
    = some (true, storeSyms (jresult [S0, S1] [[]]), true) := by decide

example : (jresult [S0, S1] [[]]).length = 2 := by decide

/-- And with no alternatives on the first store either: nine transitions. -/
example : jobs (jentry [] [S0]) 9 = some (true, [], true) := by decide

/-! ### The bounds, and the cap

The join's bound is a polynomial in the two stores' sizes and the declaration count; the
accumulator's **cap** is `2 ^ 3`, however many pairs were enumerated. -/

example : joinBound 3 2 1 = 98 := by decide

example : joinStepBound 3 2 1 0 = 284 := by decide

example : (jresult [S0, S01] [S1]).length ≤ 2 ^ jstates.length := by decide

/-- The result's records are masks, which is the hypothesis the cap needs. -/
example : (jresult [S0, S01] [S1]).all
    (fun r => decide (∃ T ∈ [S0, S1, S01], r = maskToks (maskFor jstates T))) = true := by
  decide

/-! ## The whole fold, as one machine loop

`Obligation.joinAll`, run by the machine itself: the option stores ride on the candidate stack
as a framed sequence, the loop head takes them one at a time, and each binary step's
**deduplicated** output is the next step's accumulator. The fold starts from the singleton zero
mask — the one empty obligation set — and halts when the sequence is actually spent.

The option stores are **supplied** here. Computing them is the obligation DP's job. -/

/-- The fold's entry: the singleton zero mask on the store stack, the framed sequence of option
stores on the candidate stack, nothing else. -/
def fentry (states : List (Nat ⊕ Nat)) (opts : List (List (List (Nat ⊕ Nat))))
    : TM2.Cfg wAlph WLbl WSt :=
  wcfg .over wStart (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
    (seqSyms (opts.map (fun o => (o.map (maskFor states)).map maskToks))) [] [] [] [] [])

/-- What the fold should leave on the store stack. -/
def fresult (states : List (Nat ⊕ Nat)) (opts : List (List (List (Nat ⊕ Nat))))
    : List (List Tok) :=
  (foldMasks (opts.map (fun o => o.map (maskFor states))) [maskFor states []]).map maskToks

/-- And what it denotes: one canonical obligation set per surviving mask. -/
def fsets (states : List (Nat ⊕ Nat)) (opts : List (List (List (Nat ⊕ Nat))))
    : List (List (Nat ⊕ Nat)) :=
  (foldMasks (opts.map (fun o => o.map (maskFor states))) [maskFor states []]).map
    (maskOf states)

/-! ### Three stores, overlapping alternatives and duplicates

The first store repeats an alternative, the second and third overlap with it, and the third
holds the empty obligation set as one of its choices. A thousand and sixty-five transitions,
three surviving alternatives — not the twelve pairs the three steps enumerate. -/

def fopts3 : List (List (List (Nat ⊕ Nat))) := [[S0, S1, S0], [S0, []], [[], S1]]

example : jobs (fentry jstates fopts3) 1065
    = some (true, storeSyms (fresult jstates fopts3), true) := by decide

/-- Member for member — in fact record for record — what `Obligation.joinAll` prescribes. -/
example : fsets jstates fopts3
    = Obligation.joinAll jstates id fopts3 (Obligation.joinStart jstates) := by decide

example : fsets jstates fopts3 = [S1, S0, S01] := by decide

/-- The duplicates are gone, and the cap holds — at the end and at every step. -/
example : (fresult jstates fopts3).length = 3 := by decide

example : (fresult jstates fopts3).length ≤ 2 ^ jstates.length := by decide

/-- Peak serialized work: three records of four symbols, against the capped
`2 ^ 3 * (3 + 1)`. -/
example : (storeSyms (fresult jstates fopts3)).length = 12 := by decide

example : (storeSyms (fresult jstates fopts3)).length
    ≤ 2 ^ jstates.length * (jstates.length + 1) := by decide

/-- The bound is a polynomial in the declaration count, the per-store alternative count and the
number of stores — `26395` against `1065` actual. -/
example : joinAllBound jstates.length 2 3 = 26395 := by decide

/-! ### A zero-operand fold

No stores at all: the loop head finds the sequence spent on its first look and halts in **one**
transition, with the singleton zero mask it started from — which is `Obligation.joinStart`, not
"no choices". -/

example : jobs (fentry jstates []) 1
    = some (true, storeSyms [maskToks (maskFor jstates [])], true) := by decide

example : fsets jstates [] = Obligation.joinStart jstates := by decide

example : Obligation.joinAll jstates id [] (Obligation.joinStart jstates)
    = Obligation.joinStart jstates := by decide

/-! ### Empty choices mid-fold

A store with **no** alternatives is one separator in the sequence: the step it drives enumerates
no pairs, so the accumulator becomes empty and every later step has nothing to join. The machine
still reads the rest of the sequence and halts on its actual end. -/

example : jobs (fentry jstates [[S0], [], [S1]]) 146 = some (true, [], true) := by decide

example : fsets jstates [[S0], [], [S1]] = [] := by decide

example : Obligation.joinAll jstates id [[S0], [], [S1]] (Obligation.joinStart jstates) = []
  := by decide

/-! ### Duplicate declarations

A declaration list with a repeated state gives a mask with a bit per **position**, so the mask
interface is unchanged: the fold's result denotes exactly `canon`'s own list, duplicates
included. -/

def dstates : List (Nat ⊕ Nat) := [Sum.inr 0, Sum.inr 0, Sum.inl 1]

example : maskFor dstates S0 = [true, true, false] := by decide

example : jobs (fentry dstates [[S0, S1], [S0]]) 330
    = some (true, storeSyms (fresult dstates [[S0, S1], [S0]]), true) := by decide

example : fsets dstates [[S0, S1], [S0]]
    = Obligation.joinAll dstates id [[S0, S1], [S0]] (Obligation.joinStart dstates) := by decide

example : fsets dstates [[S0, S1], [S0]] = [[Sum.inr 0, Sum.inr 0]] := by decide

/-! ## A frozen keyed layer, gathered and folded

The fold's operands are no longer handed to the machine: they are **read out of a frozen
layer**, by a mask, by the machine. The layer is one option store per declared state, in
declaration order; the gather walks it in lockstep with the obligation mask, copies out the
selected stores, puts the layer back exactly, and marks the end of the gathered sequence so the
fold stops above the layer. Gather and fold are one program: `.sl0` to `.over` to the halt. -/

/-- A layer whose entries are **tagged and permuted** against the declaration list: its first
entry is the *last* declaration, and the keys mix `Sum.inl` with `Sum.inr`. The gather reads it
positionally, so each declaration gets its own entry regardless of the table's order. -/
def gtab : Obligation.Table (Nat ⊕ Nat) :=
  [(Sum.inr 1, [S0, S01]), (Sum.inl 1, [S1]), (Sum.inr 0, [S0])]

/-- A layer with the two cases that must not be confused: `inl 1` is **present with no
alternatives** (the empty store, one separator — no choices), and `inr 1` has the **one empty
obligation set** (a store with one all-clear mask — one choice). -/
def gtab2 : Obligation.Table (Nat ⊕ Nat) :=
  [(Sum.inl 1, []), (Sum.inr 0, [S0]), (Sum.inr 1, [[]])]

/-- The entry: the obligation mask on the key stack, the frozen layer on the candidate stack,
nothing else. -/
def gentry (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat)) (m : List Bool) :
    TM2.Cfg wAlph WLbl WSt :=
  wcfg .sl0 wStart (wska (maskSyms m) [] [] [] (layerSyms (layerStores states tab)) [] [] []
    [] [])

/-- What we observe at the halt: the accumulator, whether the **layer came back** symbol for
symbol, and whether every scratch stack is empty. -/
def gjobs (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat)) (m : List Bool)
    (n : Nat) : Option (Bool × List WSym × Bool × Bool) :=
  (runSteps wProgram n (gentry states tab m)).map fun c =>
    (c.l.isNone, c.stk WStk.str,
      c.stk WStk.cand == layerSyms (layerStores states tab),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-- What the run should leave: the fold of the gathered stores. -/
def gresult (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat)) (m : List Bool) :
    List (List Tok) :=
  (foldMasks (selectStores m (layerStores states tab)) [maskFor states []]).map maskToks

/-- And what it denotes. -/
def gsets (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat)) (m : List Bool) :
    List (List (Nat ⊕ Nat)) :=
  (foldMasks (selectStores m (layerStores states tab)) [maskFor states []]).map (maskOf states)

/-! ### The key is a position, and the lookup is the table's

Each declaration gets the entry its **key** has in the table, whatever order the table is in.
Off the declared domain there is no position at all, and `Obligation.tableLookup` answers `[]` —
no choices. -/

example : layerStores jstates gtab
    = [[[false, false, true]], [[false, true, false]],
       [[false, true, false], [false, true, true]]] := by decide

example : Obligation.tableLookup gtab (Sum.inr 5) = [] := by decide

/-- A **duplicate declaration** gets the same store twice: the table's entry is a function of
its key, so positions agree whenever their declarations do. -/
example : layerStores dstates gtab
    = [[[true, true, false]], [[true, true, false]], [[false, false, false]]] := by decide

/-! ### Two obligations, a nontrivial join

The mask `{r₀, r₁}` selects two stores — `{r₀}` and `{r₀}, {r₀r₁}` — whose join is two
alternatives, not four pairs. Three hundred and eighteen transitions, and the layer comes back
exactly as it was. -/

example : gjobs jstates gtab (maskFor jstates S01) 318
    = some (true, storeSyms (gresult jstates gtab (maskFor jstates S01)), true, true) := by
  decide

example : gsets jstates gtab (maskFor jstates S01) = [S0, S01] := by decide

/-- Member for member, the fold the suffix layer's entry is built from. -/
example : gsets jstates gtab (maskFor jstates S01)
    = Obligation.joinAll jstates (Obligation.tableLookup gtab) S01
        (Obligation.joinStart jstates) := by decide

/-- Three obligations, the same layer: four hundred and one transitions, one alternative
survives. -/
example : gjobs jstates gtab (maskFor jstates jstates) 401
    = some (true, storeSyms (gresult jstates gtab (maskFor jstates jstates)), true, true) := by
  decide

example : gsets jstates gtab (maskFor jstates jstates)
    = Obligation.joinAll jstates (Obligation.tableLookup gtab) jstates
        (Obligation.joinStart jstates) := by decide

/-! ### Zero obligations

An all-clear mask gathers **nothing**: the fold halts on the marker with the accumulator it
started from — the singleton zero mask, which is `Obligation.joinStart`, not "no choices". -/

example : gjobs jstates gtab (maskFor jstates []) 47
    = some (true, storeSyms [maskToks (maskFor jstates [])], true, true) := by decide

example : gsets jstates gtab (maskFor jstates []) = Obligation.joinStart jstates := by decide

/-! ### An empty choice, and the empty obligation set

A declared state with **no** alternatives is one separator in the layer: the step it drives
enumerates no pairs, so the fold collapses to nothing. A state whose single choice is the
**empty** obligation set is a store with one all-clear mask, and the fold keeps what it had. The
serialization tells them apart. -/

example : layerStores jstates gtab2 = [[], [[false, true, false]], [[false, false, false]]] := by
  decide

example : layerSyms (layerStores jstates gtab2)
    = [WSym.ssep, WSym.tok Tok.u, WSym.tok Tok.s, WSym.tok Tok.u, WSym.sep, WSym.ssep,
       WSym.tok Tok.u, WSym.tok Tok.u, WSym.tok Tok.u, WSym.sep, WSym.ssep] := by decide

example : gjobs jstates gtab2 (maskFor jstates [Sum.inl 1, Sum.inr 0]) 91
    = some (true, [], true, true) := by decide

example : Obligation.joinAll jstates (Obligation.tableLookup gtab2) [Sum.inl 1, Sum.inr 0]
    (Obligation.joinStart jstates) = [] := by decide

example : gjobs jstates gtab2 (maskFor jstates [Sum.inr 1]) 127
    = some (true, storeSyms [maskToks (maskFor jstates [])], true, true) := by decide

example : Obligation.joinAll jstates (Obligation.tableLookup gtab2) [Sum.inr 1]
    (Obligation.joinStart jstates) = [[]] := by decide

/-! ### The charge

Linear in the serialized layer and the mask's width, plus the fold. -/

example : (layerSyms (layerStores jstates gtab)).length = 19 := by decide

example : gatherBound 19 3 = 65 := by decide

example : gatherJoinBound jstates.length 2 jstates.length 19 = 26460 := by decide

/-! ## A whole suffix-layer entry, as one machine run

The last operand supplied by hand is gone too: a declared state's **whole entry** — the
deduplicated union, over its outgoing edges, of each edge's gathered-and-folded obligations — is
one machine run over a frozen layer, which it leaves exactly as it found it.

The edges are pre-indexed as one fixed-width mask each (`edgeMasks`, which **is**
`Obligation.edgesFrom`'s canonical target sets). That is an index, not a precomputed join: the
machine still looks every target up in the layer, joins the alternatives, and deduplicates. -/

/-- Three edges out of the control root reading `0`, and one elsewhere — which `edgesFrom`
filters out. The third has **no** obligations, so its fold is `joinStart`: the one empty
obligation set. -/
def lA : Automaton (Nat ⊕ Nat) Nat :=
  { edges := [⟨Sum.inl 1, 0, S0⟩, ⟨Sum.inl 1, 0, S01⟩, ⟨Sum.inl 1, 0, []⟩,
      ⟨Sum.inr 0, 0, S1⟩]
    final := [Sum.inr 0] }

/-- The entry: nothing on the store stack, the frozen layer and the framed edge masks on the
candidate stack. -/
def eentry (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (masks : List (List Bool)) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .q0 wStart (wska [] [] [] []
    (layerSyms (layerStores states tab) ++ WSym.esep
      :: (storeSyms (masks.map maskToks) ++ WSym.ssep :: [])) [] [] [] [] [])

/-- What we observe at the halt: the entry, whether the **layer came back** symbol for symbol,
and whether every scratch stack is empty. -/
def eobs (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (masks : List (List Bool)) (n : Nat) : Option (Bool × List WSym × Bool × Bool) :=
  (runSteps wProgram n (eentry states tab masks)).map fun c =>
    (c.l.isNone, c.stk WStk.str,
      c.stk WStk.cand == layerSyms (layerStores states tab),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### The index is `edgesFrom`

One mask per outgoing edge, in `Obligation.edgesFrom`'s order; edges with another source or
letter are not there. -/

example : Obligation.edgesFrom lA (Sum.inl 1) 0
    = [⟨Sum.inl 1, 0, S0⟩, ⟨Sum.inl 1, 0, S01⟩, ⟨Sum.inl 1, 0, []⟩] := by decide

example : edgeMasks jstates lA (Sum.inl 1) 0
    = [[false, true, false], [false, true, true], [false, false, false]] := by decide

/-! ### Three edges, overlapping results

The first edge's obligation `{r₀}` leads to `{r₀}`; the second's `{r₀, r₁}` leads to `{r₀}` and
`{r₀r₁}` — so the two **overlap**, and the third contributes the empty obligation set. Four
results, three entries: the overlap is deduplicated as it arrives, not at the end. -/

example : ((Obligation.edgesFrom lA (Sum.inl 1) 0).flatMap fun e =>
    Obligation.joinAll jstates (Obligation.tableLookup gtab) e.targets
      (Obligation.joinStart jstates)).length = 4 := by decide

example : (entryMasks jstates (layerStores jstates gtab)
    (edgeMasks jstates lA (Sum.inl 1) 0) []).length = 3 := by decide

/-- A thousand and ninety-seven transitions, and the layer comes back exactly as it was. -/
example : eobs jstates gtab (edgeMasks jstates lA (Sum.inl 1) 0) 1097
    = some (true, storeSyms ((entryMasks jstates (layerStores jstates gtab)
        (edgeMasks jstates lA (Sum.inl 1) 0) []).map maskToks), true, true) := by decide

/-- **The entry is `Obligation.layer`'s**, member for member — in a different order, which is
why membership is what the theorem states and why no sorting is needed to feed the next
layer. -/
example : (entryMasks jstates (layerStores jstates gtab)
    (edgeMasks jstates lA (Sum.inl 1) 0) []).map (maskOf jstates)
    = [S01, S0, []] := by decide

example : Obligation.tableLookup (Obligation.layer jstates lA gtab 0) (Sum.inl 1)
    = [S0, S01, []] := by decide

example : ((entryMasks jstates (layerStores jstates gtab)
      (edgeMasks jstates lA (Sum.inl 1) 0) []).map (maskOf jstates)).all
    (fun T => T ∈ Obligation.tableLookup (Obligation.layer jstates lA gtab 0) (Sum.inl 1))
  && (Obligation.tableLookup (Obligation.layer jstates lA gtab 0) (Sum.inl 1)).all
    (fun T => T ∈ (entryMasks jstates (layerStores jstates gtab)
      (edgeMasks jstates lA (Sum.inl 1) 0) []).map (maskOf jstates)) := by decide

/-! ### A dead state's slot

A declared state with no outgoing edge reading this letter has **no** masks: the loop finds them
spent on its first look, puts the layer back and halts with an empty entry — forty-three
transitions — which is what `Obligation.layer` gives that state. -/

example : edgeMasks jstates lA (Sum.inr 1) 0 = [] := by decide

example : eobs jstates gtab (edgeMasks jstates lA (Sum.inr 1) 0) 43
    = some (true, [], true, true) := by decide

example : Obligation.tableLookup (Obligation.layer jstates lA gtab 0) (Sum.inr 1) = [] := by
  decide

/-! ### The charge

One iteration per outgoing edge, each charged at the capped accumulator, plus the closing
pass. -/

example : entryBound jstates.length 2 19 3 = 92536 := by decide

/-! ## A whole one-letter layer, as one machine run

The per-state loop, driven by the machine over **every** declaration: the frozen previous layer
goes in with a framed sequence of per-declaration mask stores, and one serialized entry per
declaration — empty slots included — comes out on the store stack, in declaration order and in
the same representation the run reads. Nothing is dispatched from Lean. -/

/-- Two letters out of the control root and the first auxiliary state, and a declaration with no
outgoing edge on either. -/
def lA2 : Automaton (Nat ⊕ Nat) Nat :=
  { edges := [⟨Sum.inl 1, 0, S0⟩, ⟨Sum.inl 1, 0, S01⟩, ⟨Sum.inl 1, 0, []⟩,
      ⟨Sum.inr 0, 0, S1⟩, ⟨Sum.inr 0, 1, S0⟩, ⟨Sum.inl 1, 1, S1⟩]
    final := [Sum.inr 0] }

/-- Targets canonical against a declaration list that **repeats** a state. -/
def dupA : Automaton (Nat ⊕ Nat) Nat :=
  { edges := [⟨Sum.inr 0, 0, [Sum.inr 0, Sum.inr 0]⟩, ⟨Sum.inr 0, 0, [Sum.inl 1]⟩,
      ⟨Sum.inl 1, 0, []⟩]
    final := [] }

/-- The base layer: reading nothing, each declared state leads to itself. -/
def ltab0 : Obligation.Table (Nat ⊕ Nat) := Obligation.baseTable jstates

/-- The run: the frozen layer, then the sequence of per-declaration mask stores, then the
(empty) layer being built. -/
def lentry (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (stores : List (List (List Bool))) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .y0 wStart (wska [] [] [] []
    (layerSyms stores ++ WSym.esep
      :: (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))
        ++ WSym.esep :: WSym.esep :: [])) [] [] [] [] [])

/-- What we observe at the halt: that the store stack holds the **new layer**, that the frozen
one came back symbol for symbol, and that every scratch stack is empty. -/
def lobs (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (stores : List (List (List Bool))) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (lentry states A γ stores)).map fun c =>
    (c.l.isNone, c.stk WStk.str == layerSyms (layerMasks states A γ stores),
      c.stk WStk.cand == layerSyms stores,
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### One letter, three declarations

Three declarations: the control root with three outgoing edges, one auxiliary state with one,
and one **dead slot**. A thousand three hundred and fifty-five transitions, and the frozen layer
comes back exactly as it was. -/

example : lobs jstates lA2 0 (layerStores jstates ltab0) 1355
    = some (true, true, true, true) := by decide

/-- One slot per declaration, in declaration order — the dead one empty. -/
example : (layerMasks jstates lA2 0 (layerStores jstates ltab0)).map
    (fun ms => ms.map (maskOf jstates))
    = [[S01, S0, []], [[Sum.inr 1]], []] := by decide

/-- **Against `Obligation.layer`, position by position** — the same members in a different
order, which is why the theorem states membership and why no sorting is needed to feed the next
letter. -/
example : (Obligation.layer jstates lA2 ltab0 0).map (fun p => p.2)
    = [[S0, S01, []], [[Sum.inr 1]], []] := by decide

example : ((layerMasks jstates lA2 0 (layerStores jstates ltab0)).map
    (fun ms => ms.map (maskOf jstates))).zip
      ((Obligation.layer jstates lA2 ltab0 0).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### Two successive letters

The second letter's run reads the **first run's own output**: the same `layerSyms`
representation, re-entered with no sorting and no re-encoding. Six hundred and fifty-seven
transitions, and the result is the obligation DP's two-letter table, position by position. -/

example : lobs jstates lA2 1 (layerMasks jstates lA2 0 (layerStores jstates ltab0)) 657
    = some (true, true, true, true) := by decide

example : (layerMasks jstates lA2 1 (layerMasks jstates lA2 0 (layerStores jstates ltab0))).map
    (fun ms => ms.map (maskOf jstates))
    = [[], [[Sum.inr 1]], []] := by decide

example : (Obligation.layer jstates lA2 (Obligation.layer jstates lA2 ltab0 0) 1).map
    (fun p => p.2) = [[], [[Sum.inr 1]], []] := by decide

/-! ### Duplicate declarations

A declaration list that repeats a state gives that state's **two positions the same slot** — the
entry is a function of the declaration, not of its position. -/

example : dstates = [Sum.inr 0, Sum.inr 0, Sum.inl 1] := by decide

example : lobs dstates dupA 0 (layerStores dstates (Obligation.baseTable dstates)) 1617
    = some (true, true, true, true) := by decide

example : (layerMasks dstates dupA 0 (layerStores dstates (Obligation.baseTable dstates))).map
    (fun ms => ms.map (maskOf dstates))
    = [[[Sum.inr 0, Sum.inr 0], [Sum.inl 1]], [[Sum.inr 0, Sum.inr 0], [Sum.inl 1]], [[]]] := by
  decide

example : (Obligation.layer dstates dupA (Obligation.baseTable dstates) 0).map (fun p => p.2)
    = [[[Sum.inr 0, Sum.inr 0], [Sum.inl 1]], [[Sum.inr 0, Sum.inr 0], [Sum.inl 1]], [[]]] := by
  decide

/-! ### Serialized work, and the charge

The layer in, the mask sequence, the layer out — and the bound, which is one declaration's
charge times the declaration count. -/

example : (layerSyms (layerStores jstates ltab0)).length = 15 := by decide

example : (maskSeqSyms (jstates.map (fun q => edgeMasks jstates lA2 q 0))).length = 22 := by
  decide

example : (layerSyms (layerMasks jstates lA2 0 (layerStores jstates ltab0))).length = 19 := by
  decide

example : (layerSyms (layerMasks jstates lA2 0 (layerStores jstates ltab0))).length
    ≤ jstates.length * (2 ^ jstates.length * (jstates.length + 1) + 1) := by decide

example : layerBound jstates.length 2 15 22 3 3 = 277768 := by decide

/-! ## From an encoded edge's obligation tail to a mask

The masks the layer runs read are no longer supplied: this is the machine writing one, from the
declaration list and an edge's obligation tail, both in `Encode`'s token encoding. The tail is
exactly what the generation scan leaves after the head it matched. -/

/-- The run: the declarations on the candidate stack as a store of records, the tail on the
scan's own stack, nothing else. -/
def mentry (states targets : List (Nat ⊕ Nat)) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .s0 wStart (wska [] [] [] [] (stateStore states ++ WSym.ssep :: []) [] [] []
    (tailSyms targets ++ [WSym.sep]) [])

/-- What we observe at the halt: the mask's record on the output stack, and every stack the run
borrowed left empty. -/
def mobs (states targets : List (Nat ⊕ Nat)) (n : Nat) : Option (Bool × List WSym × Bool) :=
  (runSteps wProgram n (mentry states targets)).map fun c =>
    (c.l.isNone, c.stk WStk.out,
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.cand == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### The tail is what a matched head leaves

`Encode.encEdge` is the head the generation scan matches followed by the obligation tail, so
dropping a **matching** head leaves exactly the converter's input; a **non-matching** head is
not a prefix at all. -/

example : encEdge ⟨Sum.inl 1, 0, S01⟩
    = edgeHead (Sum.inl 1) 0 ++ encListWith encState S01 := by decide

example : (edgeHead (Sum.inl 1) 0).isPrefixOf (encEdge ⟨Sum.inl 1, 0, S01⟩) = true := by decide

example : (edgeHead (Sum.inr 1) 0).isPrefixOf (encEdge ⟨Sum.inl 1, 0, S01⟩) = false := by decide

example : (encEdge ⟨Sum.inl 1, 0, S01⟩).drop (edgeHead (Sum.inl 1) 0).length
    = encListWith encState S01 := by decide

/-! ### Two obligations, and what the mask denotes

`{r₀, r₁}` against three declarations: one hundred and sixty-five transitions, and the record
the machine writes is the mask of that set — which denotes the canonical set back. -/

example : mobs jstates S01 165
    = some (true, maskSyms (maskFor jstates S01) ++ [WSym.sep], true) := by decide

example : maskFor jstates S01 = [false, true, true] := by decide

example : maskOf jstates (maskFor jstates S01) = Saturation.canon jstates S01 := by decide

/-! ### A tagged collision

The declarations are `⟨inl 1, inr 0, inr 1⟩`, and the obligation is the **control location**
`inl 1`: the first bit is set and the auxiliary state with the *same index* stays clear.
`encState` tags them apart, so neither answers the other's lookup. -/

example : mobs jstates [Sum.inl 1] 149
    = some (true, maskSyms (maskFor jstates [Sum.inl 1]) ++ [WSym.sep], true) := by decide

example : maskFor jstates [Sum.inl 1] = [true, false, false] := by decide

example : mobs jstates [Sum.inr 1, Sum.inl 1] 170
    = some (true, maskSyms (maskFor jstates [Sum.inr 1, Sum.inl 1]) ++ [WSym.sep], true) := by
  decide

example : maskFor jstates [Sum.inr 1, Sum.inl 1] = [true, false, true] := by decide

/-! ### No obligations: the dead slot's mask

An edge with an empty target list — one unary zero and nothing else — gives the **all-clear**
mask, which is the empty obligation set, in a hundred and twelve transitions. -/

example : mobs jstates [] 112
    = some (true, maskSyms (maskFor jstates []) ++ [WSym.sep], true) := by decide

example : maskFor jstates [] = [false, false, false] := by decide

/-! ### Duplicate declarations

A declaration list that repeats a state sets **both** its bits: the lookup is asked once per
position. -/

example : mobs dstates [Sum.inr 0] 121
    = some (true, maskSyms (maskFor dstates [Sum.inr 0]) ++ [WSym.sep], true) := by decide

example : maskFor dstates [Sum.inr 0] = [true, true, false] := by decide

/-! ### The charge

Polynomial in the encoded sizes: the target count, the split store, the longest declaration
encoding and the declaration count. -/

example : (stateStore S01).length = 7 := by decide

example : tailMaskBound jstates.length S01.length (stateStore S01).length 3 = 402 := by decide

/-! ## One declaration's slot, from the frozen store

The last supplied masks go: the generation scan matches the head `edgeHead q γ` over the frozen
edge store, and the slot builder converts each matching record's obligation tail, filing the
masks into one serialized slot — the exact symbols a layer entry run reads. -/

/-- Two matching edges, one whose source has the **same index but the other tag**, one with
another letter, and one with **no obligations**. -/
def sA : Automaton (Nat ⊕ Nat) Nat :=
  { edges := [⟨Sum.inl 1, 0, S0⟩, ⟨Sum.inr 1, 0, S01⟩, ⟨Sum.inl 1, 0, S01⟩,
      ⟨Sum.inl 1, 1, S1⟩, ⟨Sum.inl 1, 0, []⟩]
    final := [] }

/-- The run: the head on the key stack, the frozen store on the store stack, and the declaration
records framed below the slot builder's mark. -/
def sentry (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat)
    (γ : Nat) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .gcmp wStart (wska (keySyms (edgeHead q γ)) [] (edgeStore A.edges) []
    (WSym.gmark :: (stateStore states ++ WSym.ssep :: [])) [] [] [] [] [])

/-- What we observe at the halt: that the store stack holds **exactly** the slot a layer entry
run reads, that the declaration records and the frozen store came back, and that every borrowed
stack is empty. -/
def sobs (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat)
    (γ : Nat) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (sentry states A q γ)).map fun c =>
    (c.l.isNone,
      c.stk WStk.str == storeSyms ((edgeMasks states A q γ).map maskToks),
      c.stk WStk.cand == stateStore states ++ WSym.ssep :: edgeStore A.edges,
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### Three matching edges, and the ones that do not match

`edgesFrom` keeps the three edges out of the control root reading `0` — including the one with
no obligations — and drops the edge whose source is the **auxiliary state of the same index**
and the edge with another letter. -/

example : Obligation.edgesFrom sA (Sum.inl 1) 0
    = [⟨Sum.inl 1, 0, S0⟩, ⟨Sum.inl 1, 0, S01⟩, ⟨Sum.inl 1, 0, []⟩] := by decide

example : edgeMasks jstates sA (Sum.inl 1) 0
    = [[false, true, false], [false, true, true], [false, false, false]] := by decide

/-- A thousand and thirty-five transitions: one pass over the whole store, then one conversion
per match. The slot is exactly what a layer entry run reads, and the store comes back. -/
example : sobs jstates sA (Sum.inl 1) 0 1035 = some (true, true, true, true) := by decide

/-! ### The tagged source, on its own

Asking for the **auxiliary** state of index 1 matches exactly the one edge the previous run
skipped — the tags are what tell them apart. -/

example : edgeMasks jstates sA (Sum.inr 1) 0 = [[false, true, true]] := by decide

example : sobs jstates sA (Sum.inr 1) 0 595 = some (true, true, true, true) := by decide

/-! ### No matching edge

A letter no edge reads: the scan passes over every record, the frame is laid down, no conversion
runs, and the slot is empty — three hundred and thirty-five transitions. -/

example : edgeMasks jstates sA (Sum.inl 1) 2 = [] := by decide

example : sobs jstates sA (Sum.inl 1) 2 335 = some (true, true, true, true) := by decide

/-! ### Duplicate declarations

A declaration list that repeats a state sets both its bits in every mask of the slot. -/

example : edgeMasks dstates sA (Sum.inl 1) 0
    = [[true, true, false], [true, true, false], [false, false, false]] := by decide

example : sobs dstates sA (Sum.inl 1) 0 974 = some (true, true, true, true) := by decide

/-! ### The charge

The whole table is charged — the records passed over as well as the ones matched — and the rest
is linear in the serialized frame per match. -/

example : (edgeStore sA.edges).length = 52 := by decide

example : (sA.edges.map encEdge).length = 5 := by decide

example : slotBound jstates.length 2 7 11 7 3 20 5 52 24 3 5 = 2232 := by decide

/-! ## The whole one-letter mask sequence, driven over the declaration records

The last Lean-built input goes: the machine is handed the frozen edge store, the declaration
records **twice** — the copy it hands back and the copy its loop reads — and the encoded letter,
and it produces the serialized mask sequence a layer run reads. Every head is built at runtime
from a declaration record and the letter, and every mask is written by the converter from a
record of the store. -/

/-- The run: the declaration records, the frozen store, the records still to come, the letter,
and an empty accumulator — and nothing else on any stack. -/
def qentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat) :
    TM2.Cfg wAlph WLbl WSt :=
  wcfg .p0 wStart (wska [] [] [] []
    (stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
      :: (stateStore sts ++ WSym.ssep
        :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep :: [])))) [] [] [] [] [])

/-- What we observe at the halt: that the store stack holds **exactly** `maskSeqSyms` of every
declaration's edge masks, that the declaration records and the frozen store came back, and that
every borrowed stack is empty. -/
def qobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat) (n : Nat) :
    Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (qentry sts A γ)).map fun c =>
    (c.l.isNone,
      c.stk WStk.str == maskSeqSyms (sts.map fun q => edgeMasks sts A q γ),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep :: edgeStore A.edges,
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### One declaration

Nine hundred and sixty-eight transitions: the slot run of the previous section, plus the driver's
own two passes over the frame, the pass that lays the sequence down in order, and the look that
finds nothing below it in the frame — so the sequence is all that was asked for. -/

example : qobs [Sum.inl 1] sA 0 968 = some (true, true, true, true) := by decide

/-! ### Three declarations, a dead slot, and tagged equal indexes

`jstates` declares the control root of index 1, the auxiliary state of index 0 and the auxiliary
state of index **1**: the first and the third have the same index and different tags, and each
gets its own head and its own slot. The middle declaration has no outgoing edge at all, and its
slot is **empty** — one store mark and the driver's, which is how a declaration that leads
nowhere is told from one that leads to the empty obligation set. -/

example : jstates.map (fun q => edgeMasks jstates sA q 0)
    = [[[false, true, false], [false, true, true], [false, false, false]], [],
      [[false, true, true]]] := by decide

example : qobs jstates sA 0 2598 = some (true, true, true, true) := by decide

/-! ### A letter no edge reads

Every declaration's scan passes over the whole store and matches nothing: three empty slots, in
sixteen hundred and ten transitions — and the sequence is still one slot per declaration. -/

example : jstates.map (fun q => edgeMasks jstates sA q 2) = [[], [], []] := by decide

example : (maskSeqSyms (jstates.map fun q => edgeMasks jstates sA q 2)).length = 6 := by decide

example : qobs jstates sA 2 1610 = some (true, true, true, true) := by decide

/-! ### A repeated declaration

`dstates` declares the auxiliary state of index 0 **twice**: the loop reads the record twice, so
the sequence has two slots for it — the same slot, in both positions — and every mask in the
third declaration's slot sets both of its bits. -/

example : dstates.map (fun q => edgeMasks dstates sA q 0)
    = [[], [], [[true, true, false], [true, true, false], [false, false, false]]] := by decide

example : qobs dstates sA 0 2222 = some (true, true, true, true) := by decide

/-! ### The charge

One slot run per declaration, charged at the largest head and the most matching tails any
declaration has, plus the driver's own passes and the finish — polynomial in the serialized
inputs. -/

example : (maskSeqSyms (jstates.map fun q => edgeMasks jstates sA q 0)).length = 22 := by decide

example : seqBound jstates.length 2 7 11 7 3 20 5 52 24 3 1 12 22 = 8202 := by decide


/-! ## A whole letter, end to end, in one machine

The producer's finish is **routed into the layer run**: with the producer's exit mark below the
frozen previous layer in the frame, the look the finished sequence is read at hands it over
instead of halting. What goes in is the declaration records, the encoded letter, the frozen edge
store and the previous serialized layer — **no edge masks** — and what comes out is the next
layer. Nothing moves the intermediate sequence from outside these runs. -/

/-- The run: the declaration records, the frozen store, the records still to come, the letter,
an empty accumulator, and then the producer's exit mark with the frozen previous layer behind
it. -/
def centry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (stores : List (List (List Bool))) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .p0 wStart (wska [] [] [] []
    (stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
      :: (stateStore sts ++ WSym.ssep
        :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep
          :: WSym.lmark :: (layerSyms stores ++ WSym.esep :: []))))) [] [] [] [] [])

/-- What we observe at the halt: that the store stack holds the **next layer**, that the frame
holds the spent layer, its mark, the declaration records and the frozen edge store — reusable for
the pending letters — and that every borrowed stack is empty. -/
def cobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (stores : List (List (List Bool))) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (centry sts A γ stores)).map fun c =>
    (c.l.isNone, c.stk WStk.str == layerSyms (layerMasks sts A γ stores),
      c.stk WStk.cand == layerSyms stores ++ WSym.esep
        :: (stateStore sts ++ WSym.ssep :: edgeStore A.edges),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### One letter from raw edge records

Three declarations, the base layer, and the letter `0`: four thousand one hundred and eleven
transitions take the machine from **encoded edge records** to the next layer — the mask sequence
produced, handed across in a hundred and fifty-three transitions of this machine, and the layer
run performed. No `edgeMasks` is supplied anywhere in the input. -/

example : cobs jstates lA2 0 (layerStores jstates ltab0) 4111
    = some (true, true, true, true) := by decide

/-- And the layer it computes is `Obligation.layer`'s, position by position. -/
example : (layerMasks jstates lA2 0 (layerStores jstates ltab0)).map
    (fun ms => ms.map (maskOf jstates))
    = [[[Sum.inr 0, Sum.inr 1], [Sum.inr 0], []], [[Sum.inr 1]], []] := by decide

example : ((layerMasks jstates lA2 0 (layerStores jstates ltab0)).map
    (fun ms => ms.map (maskOf jstates))).zip
      ((Obligation.layer jstates lA2 ltab0 0).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### The next letter, on the layer the last run produced

The second letter's run is given the **first run's own output layer**, serialized in the same
representation: two thousand nine hundred and thirty-eight transitions, again from the raw edge
records. -/

example : cobs jstates lA2 1 (layerMasks jstates lA2 0 (layerStores jstates ltab0)) 2938
    = some (true, true, true, true) := by decide

/-! ### Duplicate declarations, and no declarations at all

A declaration list that repeats a state gives that state's two positions the same slot and the
same entry; an **empty** declaration list produces an empty sequence and an empty layer in a
hundred and thirty-eight transitions, the handoff included. -/

example : cobs dstates dupA 0 (layerStores dstates (Obligation.baseTable dstates)) 3898
    = some (true, true, true, true) := by decide

example : cobs [] lA2 0 [] 139 = some (true, true, true, true) := by decide

/-! ### The charge

The producer, the handoff and the layer run, each counted. The handoff is exactly
`2 * SP + 2 * SQ + SL + SM + 11` transitions — a hundred and fifty-three here — and the only
exponential is the one the canonical store cap already carries inside `layerBound`. -/

example : seqHandoffBound 11 57 15 22 = 153 := by decide

example : letterBound 3 2 8 11 7 3 12 6 57 16 3 1 12 22 15 1 3 = 118621 := by decide


set_option maxHeartbeats 4000000

/-! ## A whole replacement word, as one machine run

The word driver closes the circle: one letter run per letter of a **framed encoded word**, the
layer each run computes becoming the next run's previous layer and the spent one discarded, with
the frozen edge store and the outer frame carried through. The machine holds one layer at a time,
and no intermediate layer is precomputed or moved from outside.

The dynamic program reads the word right to left, and the machine consumes the frame front to
back, so the framed word is the replacement word **last letter first** — the order a query reader
hands a suffix over in. -/

/-- The run: the serialized base layer on the store stack, and the declaration records, the
frozen edge store and the framed word on the candidate stack. -/
def wentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (cs : List Nat)
    (stores : List (List (List Bool))) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .g0 wStart (wska [] [] (layerSyms stores) []
    (stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
      :: (letterStore cs ++ WSym.ssep :: []))) [] [] [] [] [])

/-- What the machine should leave: one layer per letter applied in frame order. -/
def wexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (cs : List Nat)
    (stores : List (List (List Bool))) : List (List (List Bool)) :=
  cs.foldl (fun st γ => layerMasks sts A γ st) stores

/-- What we observe at the halt: the layer the whole word leads to on the store stack, the
declaration records and the frozen edge store back in the frame, and every borrowed stack
empty. -/
def wobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (cs : List Nat)
    (stores : List (List (List Bool))) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (wentry sts A cs stores)).map fun c =>
    (c.l.isNone, c.stk WStk.str == layerSyms (wexp sts A cs stores),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep :: edgeStore A.edges,
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### The empty word

No letter to read: the look that would take one finds the word's mark, and the base layer is the
answer — a hundred and fifty-seven transitions, which is the frame taken apart and put back. -/

example : letterStore ([] : List Nat) = [] := by decide

example : wobs jstates lA2 [] (layerStores jstates ltab0) 157
    = some (true, true, true, true) := by decide

example : wexp jstates lA2 [] (layerStores jstates ltab0) = layerStores jstates ltab0 := by
  decide

/-! ### One letter

Four thousand four hundred and sixty-three transitions from encoded edge records, the base layer
and a one-letter word. -/

example : wobs jstates lA2 [0] (layerStores jstates ltab0) 4463
    = some (true, true, true, true) := by decide

/-! ### Two letters, in both orders

The two letters of `lA2` do **not** commute: reading `0` then `1` is not reading `1` then `0`,
and the machine computes a different layer in each case — in a different number of transitions,
because the layers it carries have different sizes. Against the dynamic program: the frame order
is the DP's own right-to-left order, so consuming `[0, 1]` is `leadTable` of `[1, 0]`. -/

example : wobs jstates lA2 [0, 1] (layerStores jstates ltab0) 7612
    = some (true, true, true, true) := by decide

example : wobs jstates lA2 [1, 0] (layerStores jstates ltab0) 7208
    = some (true, true, true, true) := by decide

example : (wexp jstates lA2 [0, 1] (layerStores jstates ltab0)).map
    (fun ms => ms.map (maskOf jstates)) = [[], [[Sum.inr 1]], []] := by decide

example : (wexp jstates lA2 [1, 0] (layerStores jstates ltab0)).map
    (fun ms => ms.map (maskOf jstates)) = [[[Sum.inr 0], []], [], []] := by decide

/-- **Against `Obligation.leadTable`**, position by position — the same members in a possibly
different order, which is why the theorem states membership. -/
example : ((wexp jstates lA2 [0, 1] (layerStores jstates ltab0)).map
      (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [1, 0]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

example : ((wexp jstates lA2 [1, 0] (layerStores jstates ltab0)).map
      (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [0, 1]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-- And the empty word is the base table. -/
example : ((wexp jstates lA2 [] (layerStores jstates ltab0)).map
      (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 []).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### Duplicate declarations, and a dead one

`dstates` repeats a state and `dupA` leaves one declaration with no outgoing edge: two letters
over them take nine thousand four hundred and seventy transitions, and the repeated state's
two positions keep the same entry throughout. -/

example : wobs dstates dupA [0, 0] (layerStores dstates (Obligation.baseTable dstates)) 9470
    = some (true, true, true, true) := by decide

/-! ### The charge

One letter run per letter, each charged at the widest serialized layer the canonical cap allows
and the longest encoded letter the word has, plus the per-letter frame rebuild and the finish. -/

example : 3 * (2 ^ 3 * (3 + 1) + 1) = 99 := by decide

example : wordStepBound 3 2 8 11 7 3 12 6 57 16 3 1 12 22 99 1 3 5 = 125479 := by decide

example : wordFinishBound 11 57 99 = 256 := by decide

example : wordBound 3 2 8 11 7 3 12 6 57 16 3 1 12 22 99 1 3 5 2 = 251214 := by decide


/-! ## The base layer, built on the machine, and the whole startup-to-answer run

The last supplied input goes: the dynamic program's starting table is built from the declaration
records themselves, by the same mask writer the edge masks use. Declaration `q`'s entry is the one
mask with **every** position holding that same tagged state set. -/

/-- The run: the declaration records twice — the copy every mask is written against and the copy
the loop reads — then the frozen edge store and the framed word. **No base layer.** -/
def bentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (cs : List Nat) :
    TM2.Cfg wAlph WLbl WSt :=
  wcfg .b0 wStart (wska [] [] [] []
    (stateStore sts ++ WSym.ssep :: (stateStore sts ++ WSym.ssep
      :: (edgeStore A.edges ++ WSym.esep :: (letterStore cs ++ WSym.ssep :: []))))
    [] [] [] [] [])

/-- What the machine should leave: the base layer, then one layer per letter in frame order. -/
def bexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (cs : List Nat) :
    List (List (List Bool)) :=
  cs.foldl (fun st γ => layerMasks sts A γ st) (baseStores sts)

/-- What we observe at the halt: that layer on the store stack, the declaration records and the
frozen edge store back in the frame, and every borrowed stack empty. -/
def bobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (cs : List Nat) (n : Nat) :
    Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (bentry sts A cs)).map fun c =>
    (c.l.isNone, c.stk WStk.str == layerSyms (bexp sts A cs),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep :: edgeStore A.edges,
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### Tagged equal indexes, and repeated declarations

`jstates` declares the control root of index 1, the auxiliary state of index 0 and the auxiliary
state of index **1**: each gets its own position, and the two of index 1 are **not** confused.
`dstates` declares the auxiliary state of index 0 **twice**: its mask sets **both** positions —
every declaration of that state, not just the one being read — which is what makes the layer a
function of the declaration rather than of its position. -/

example : baseStores jstates
    = [[[true, false, false]], [[false, true, false]], [[false, false, true]]] := by decide

example : baseStores dstates
    = [[[true, true, false]], [[true, true, false]], [[false, false, true]]] := by decide

example : (baseStores dstates).map (fun ms => ms.map (maskOf dstates))
    = [[[Sum.inr 0, Sum.inr 0]], [[Sum.inr 0, Sum.inr 0]], [[Sum.inl 1]]] := by decide

/-- No declarations: an empty layer, and the run is just the frame taken apart and put back. -/
example : baseStores ([] : List (Nat ⊕ Nat)) = [] := by decide

example : (layerSyms (baseStores jstates)).length = 3 * (3 + 2) := by decide

/-! ### The runs

An empty declaration list in a hundred and thirty transitions; three declarations and the
empty word in eight hundred and fifty-nine, which is base formation alone; then one and two
letters on top of it. -/

example : bobs ([] : List (Nat ⊕ Nat)) lA2 [] 130 = some (true, true, true, true) := by decide

example : bobs jstates lA2 [] 859 = some (true, true, true, true) := by decide

example : bobs jstates lA2 [0] 5165 = some (true, true, true, true) := by decide

/-! ### The order-sensitive two-letter test, prepared and evaluated

The same two letters in both orders, each from the declaration records and the encoded edge store
with **no layer supplied**: a different answer and a different number of transitions, and each is
`Obligation.leadTable` of the reversed frame order, position by position. -/

example : bobs jstates lA2 [0, 1] 8314 = some (true, true, true, true) := by decide

example : bobs jstates lA2 [1, 0] 7910 = some (true, true, true, true) := by decide

example : (bexp jstates lA2 [0, 1]).map (fun ms => ms.map (maskOf jstates))
    = [[], [[Sum.inr 1]], []] := by decide

example : ((bexp jstates lA2 [0, 1]).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [1, 0]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

example : ((bexp jstates lA2 [1, 0]).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [0, 1]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-- And the empty word is the base table itself. -/
example : ((bexp jstates lA2 []).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 []).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### Duplicate and dead declarations, with a letter -/

example : bobs dstates dupA [0] 4750 = some (true, true, true, true) := by decide

/-! ### The charge

One writer run per declaration — each a lookup per declaration — the frame taken apart and put
back, and the symbols the mask adds. Quadratic in the serialized declarations. -/

example : baseStepBound 3 11 3 = 402 := by decide

example : baseBound 3 11 3 = 1260 := by decide


/-! ## From a canonically encoded word

The last Lean-computed input goes: the word arrives as `Encode` writes it — a unary count, then
one self-delimiting unary letter after another — and the machine turns the **letters** around
itself while keeping **each letter's own token order**. -/

example : wordSyms ([] : List Nat) = [WSym.tok Tok.s] := by decide

example : wordSyms [2]
    = [WSym.tok Tok.u, WSym.tok Tok.s, WSym.tok Tok.u, WSym.tok Tok.u, WSym.tok Tok.s] := by
  decide

/-- A single nonzero unary letter, turned around: the record's tokens keep their order and the
terminator is written after them. -/
example : letterStore [2].reverse
    = [WSym.tok Tok.u, WSym.tok Tok.u, WSym.tok Tok.s, WSym.sep] := by decide

/-- Two letters: the **letters** are reversed, each letter's unary tokens are not. -/
example : wordSyms [0, 1]
    = [WSym.tok Tok.u, WSym.tok Tok.u, WSym.tok Tok.s, WSym.tok Tok.s, WSym.tok Tok.u,
      WSym.tok Tok.s] := by decide

example : letterStore [0, 1].reverse
    = [WSym.tok Tok.u, WSym.tok Tok.s, WSym.sep, WSym.tok Tok.s, WSym.sep] := by decide

/-- The run: the declaration records twice, the frozen edge store, the canonical word, and a
trailer below it. **No reverse, no base layer, no masks.** -/
def kentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (word : List Nat)
    (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .k0 wStart (wska [] [] [] []
    (stateStore sts ++ WSym.ssep :: (stateStore sts ++ WSym.ssep
      :: (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: trailer))))
    [] [] [] [] [])

/-- What the machine should leave: the layers applied in the order the dynamic program reads the
word — right to left, which is the frame order after the turn-around. -/
def kexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (word : List Nat) :
    List (List (List Bool)) :=
  word.reverse.foldl (fun st γ => layerMasks sts A γ st) (baseStores sts)

/-- What we observe at the halt: that layer on the store stack, the declaration records, the
frozen edge store **and the trailer** back in the frame, and every borrowed stack empty. -/
def kobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (word : List Nat)
    (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (kentry sts A word trailer)).map fun c =>
    (c.l.isNone, c.stk WStk.str == layerSyms (kexp sts A word),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ trailer),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### The runs

The empty word in a thousand and thirty transitions — the count skipped, no letter, the base
layer built; then one letter, then the same two letters in both orders. -/

example : kobs jstates lA2 [] [] 1030 = some (true, true, true, true) := by decide

example : kobs jstates lA2 [0] [] 5346 = some (true, true, true, true) := by decide

example : kobs jstates lA2 [0, 1] [] 8105 = some (true, true, true, true) := by decide

example : kobs jstates lA2 [1, 0] [] 8509 = some (true, true, true, true) := by decide

/-- **Against `Obligation.leadTable`** — and now in the word's **own** order, because the machine
turned it around. -/
example : (kexp jstates lA2 [0, 1]).map (fun ms => ms.map (maskOf jstates))
    = [[[Sum.inr 0], []], [], []] := by decide

example : ((kexp jstates lA2 [0, 1]).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [0, 1]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

example : ((kexp jstates lA2 [1, 0]).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [1, 0]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### An untouched trailer

The same two letters with a trailer below the word: the **same** number of transitions, and the
trailer comes back symbol for symbol — the pass reads nothing below the word's mark. -/

example : kobs jstates lA2 [0, 1] [WSym.esep, WSym.tok Tok.l] 8105
    = some (true, true, true, true) := by decide

/-! ### A nonzero unary letter over duplicate and dead declarations -/

example : kobs dstates dupA [2] [] 2234 = some (true, true, true, true) := by decide

example : ((kexp jstates lA2 [2]).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [2]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### The transfer's charge

The frame dug down to the word and rebuilt, the count skipped, `2 * LT + 3` transitions a letter,
and the two order-preserving passes. -/

example : (letterStore [0, 1].reverse).length = 5 := by decide

example : wordPrepBound 11 57 2 5 2 = 197 := by decide


/-! ## One rule's step, from a canonical `encRule` record

A rule record is four unary numbers — source, popped symbol, target count, first target's
location — and then that target's replacement word. The word carries no mark saying where it ends:
its own unary count does, and the slice uses it as a counter. -/

/-- A rule with **two** targets: the first pushes two letters, the second one. -/
def rr : Rule Nat Nat := ⟨1, 0, [⟨1, [0, 1]⟩, ⟨0, [2]⟩]⟩

/-- And one whose only target pushes **nothing**. -/
def rr0 : Rule Nat Nat := ⟨1, 0, [⟨1, []⟩]⟩

/-- **The canonical record splits exactly as the slice reads it**: the head, then the first
target's word, then the rest of the targets. -/
example : (encRule rr).map WSym.tok
    = ruleHeadSyms 1 0 2 1
      ++ (wordSyms [0, 1] ++ ((rr.targets.tail.flatMap encTarget).map WSym.tok)) := by decide

example : (encRule rr0).map WSym.tok = ruleHeadSyms 1 0 1 1 ++ (wordSyms [] ++ []) := by decide

/-- The run: the declaration records twice, the frozen edge store, and the rule record — with
whatever follows the first target's word left below it. -/
def nentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (src pp ntg loc : Nat) (push : List Nat) (tail : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .n0 wStart (wska [] [] [] []
    (stateStore sts ++ WSym.ssep :: (stateStore sts ++ WSym.ssep
      :: (edgeStore A.edges ++ WSym.esep
        :: (ruleHeadSyms src pp ntg loc ++ (wordSyms push ++ tail))))) [] [] [] [] [])

def nexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (push : List Nat) :
    List (List (List Bool)) :=
  push.reverse.foldl (fun st γ => layerMasks sts A γ st) (baseStores sts)

/-- What we observe at the halt: the suffix table of the **first target's** word on the store
stack, and the declaration records, the frozen edge store, the rule's **head** and the remainder
of the record back in the frame. -/
def nobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (src pp ntg loc : Nat) (push : List Nat) (tail : List WSym) (n : Nat) :
    Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (nentry sts A src pp ntg loc push tail)).map fun c =>
    (c.l.isNone, c.stk WStk.str == layerSyms (nexp sts A push),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep
        :: (edgeStore A.edges ++ (ruleHeadSyms src pp ntg loc ++ tail)),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### Two targets, a nonempty word, and the remainder preserved

The rule above, with its second target's encoding and the record's terminator below the word:
eight thousand three hundred and nine transitions, and the head and the remainder come back. -/

example : nobs jstates lA2 1 0 2 1 [0, 1]
      ((rr.targets.tail.flatMap encTarget).map WSym.tok ++ [WSym.sep]) 8309
    = some (true, true, true, true) := by decide

example : ((nexp jstates lA2 [0, 1]).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 [0, 1]).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### An empty replacement word

One target that pushes nothing: the count is zero, no letter is moved, and the suffix table is the
base layer — twelve hundred and twenty transitions. -/

example : nobs jstates lA2 1 0 1 1 [] [] 1220 = some (true, true, true, true) := by decide

example : ((nexp jstates lA2 []).map (fun ms => ms.map (maskOf jstates))).zip
    ((Obligation.leadTable jstates lA2 []).map (fun p => p.2))
    |>.all (fun p => p.1.all (fun T => T ∈ p.2) && p.2.all (fun T => T ∈ p.1)) := by decide

/-! ### Declared and tagged keys, with a trailer

Duplicate and dead declarations, a nonzero unary letter, and two symbols of the rule store below
the record — all returned. -/

example : nobs dstates dupA 1 0 2 1 [2] [WSym.sep, WSym.tok Tok.l] 2369
    = some (true, true, true, true) := by decide

/-! ### The slice's charge -/

example : (ruleHeadSyms 1 0 2 1).length = 8 := by decide

example : ((([0, 1] : List Nat).flatMap encNat).map WSym.tok).length = 3 := by decide

example : ruleSliceBound 11 57 8 2 3 = 204 := by decide


/-! ## One target's gather and join, on the machine

The suffix table a target's replacement word leads to is on the store stack and the target's
**location** is on the frame — and the machine writes that location's mask itself, selects the
location's entry with it, and folds that entry into the identity accumulator. No mask and no entry
is supplied. -/

/-- The entry: the target's suffix table on the store stack, its location on the frame above the
declaration records, and whatever else the frame holds below. -/
def tentry (sts : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat)) (loc : Nat)
    (rest : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .j0 wStart (wska [] [] (layerSyms (layerStores sts tab)) []
    ((encNat loc).map WSym.tok ++ (stateStore sts ++ WSym.ssep :: rest)) [] [] [] [] [])

/-- What we observe at the gather's merge: that the fold's result is on the store stack and the
**residual frame** — the table and whatever was below it — came back. -/
def tobs (sts : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat)) (loc : Nat)
    (rest : List WSym) (n : Nat) : Option (Bool × Bool × Bool) :=
  (runSteps wProgram n (tentry sts tab loc rest)).map fun c =>
    (c.l == some WLbl.m1,
      c.stk WStk.str == storeSyms (gresult sts tab (maskFor sts [Sum.inl loc])),
      c.stk WStk.cand == layerSyms (layerStores sts tab) ++ rest)

/-! ### A target whose entry matters

The layer `gtab` gives the auxiliary state of index 1 two alternatives; selecting the control root
of index 1 — the location a target `⟨1, …⟩` enters — and folding gives that location's own
entry, in three hundred and eighty-one transitions to the merge. -/

example : tobs jstates gtab 1 [] 381 = some (true, true, true) := by decide

example : gsets jstates gtab (maskFor jstates [Sum.inl 1]) = [[Sum.inr 1]] := by decide

/-! ### A dead target

A location that is **not declared**: its mask selects nothing, so the fold returns the identity —
the singleton canonical **empty** obligation set — in three hundred and sixty-eight transitions.
This is also the zero-target answer. -/

example : tobs jstates gtab 7 [] 368 = some (true, true, true) := by decide

example : gsets jstates gtab (maskFor jstates [Sum.inl 7]) = [[]] := by decide

example : Obligation.joinStart jstates = [[]] := by decide

/-! ### A preserved trailer, and tagged/duplicate declarations -/

example : tobs jstates gtab 1 [WSym.esep, WSym.tok Tok.r] 381 = some (true, true, true) := by
  decide

example : tobs dstates gtab 0 [] 264 = some (true, true, true) := by decide


/-! ## The per-rule fold, from a carried accumulator

The fold the machine already has takes **any** accumulator, so a rule's targets can be joined one
at a time into the accumulator carried from the targets already done. These runs are the real
thing: `.over` with the carried accumulator's masks on the store stack and the targets' entries as
the framed sequence. -/

/-- The entry: the carried accumulator's masks on the store stack, the targets' entries framed. -/
def aentry (sts : List (Nat ⊕ Nat)) (accT : List (List (Nat ⊕ Nat)))
    (opts : List (List (List (Nat ⊕ Nat)))) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .over wStart (wska [] [] (storeSyms ((accT.map (maskFor sts)).map maskToks)) []
    (seqSyms (opts.map (fun o => (o.map (maskFor sts)).map maskToks))) [] [] [] [] [])

def aresult (sts : List (Nat ⊕ Nat)) (accT : List (List (Nat ⊕ Nat)))
    (opts : List (List (List (Nat ⊕ Nat)))) : List (List Tok) :=
  (foldMasks (opts.map (fun o => o.map (maskFor sts))) (accT.map (maskFor sts))).map maskToks

def asets (sts : List (Nat ⊕ Nat)) (accT : List (List (Nat ⊕ Nat)))
    (opts : List (List (List (Nat ⊕ Nat)))) : List (List (Nat ⊕ Nat)) :=
  (foldMasks (opts.map (fun o => o.map (maskFor sts))) (accT.map (maskFor sts))).map
    (maskOf sts)

def aobs (sts : List (Nat ⊕ Nat)) (accT : List (List (Nat ⊕ Nat)))
    (opts : List (List (List (Nat ⊕ Nat)))) (n : Nat) : Option (Bool × Bool × Bool) :=
  (runSteps wProgram n (aentry sts accT opts)).map fun c =>
    (c.l.isNone, c.stk WStk.str == storeSyms (aresult sts accT opts),
      c.stk WStk.cand == [])

/-! ### Two declared targets, each contributing differently

The accumulator carried in is `{inr 0}`; the first target's entry forces `inl 1`, the second
offers `inr 1` or `inr 0`. Both matter: two hundred and fifty-eight transitions, and the result is
the two conjunctions, canonical and deduplicated. -/

example : aobs jstates [[Sum.inr 0]] [[[Sum.inl 1]], [[Sum.inr 1], [Sum.inr 0]]] 258
    = some (true, true, true) := by decide

example : asets jstates [[Sum.inr 0]] [[[Sum.inl 1]], [[Sum.inr 1], [Sum.inr 0]]]
    = [[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 1, Sum.inr 0]] := by decide

/-- And that is `Obligation.joinAll`'s own answer for those two entries folded into that
accumulator. -/
example : Obligation.joinAll jstates
      (fun q => if q == Sum.inl 1 then [[Sum.inl 1]] else [[Sum.inr 1], [Sum.inr 0]])
      [Sum.inl 1, Sum.inr 1] [[Sum.inr 0]]
    = [[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 1, Sum.inr 0]] := by decide

/-! ### A declared target with an empty entry annihilates

Nothing to conjoin with: the fold returns **no** obligation set, in thirty-three transitions —
which is not the identity. -/

example : aobs jstates [[Sum.inr 0]] [[]] 33 = some (true, true, true) := by decide

example : asets jstates [[Sum.inr 0]] [[]] = [] := by decide

/-! ### Zero targets return the carried accumulator

One transition — the loop head finds the sequence spent — and the accumulator comes back as it
went in, which is **not** `joinStart` unless that is what was carried. -/

example : aobs jstates [[Sum.inr 0]] [] 1 = some (true, true, true) := by decide

example : asets jstates [[Sum.inr 0]] [] = [[Sum.inr 0]] := by decide

example : Obligation.joinAll jstates (fun _ : Nat ⊕ Nat => ([] : List (List (Nat ⊕ Nat))))
    [] [[Sum.inr 0]] = [[Sum.inr 0]] := by decide

/-- Off the declared domain, the identity — `inl 7` is not declared, so it contributes nothing. -/
example : Saturation.canon jstates [Sum.inl 7] = [] := by decide

example : Obligation.joinAll jstates (fun _ : Nat ⊕ Nat => ([] : List (List (Nat ⊕ Nat))))
    (Saturation.canon jstates [Sum.inl 7]) [[Sum.inr 0]] = [[Sum.inr 0]] := by decide


/-! ## A whole rule's targets, by the machine's own count

The loop takes a canonical `encRule` record — source, popped symbol, target count, then the
targets, each a location and a counted replacement word — the declaration records, the frozen
encoded edge store and the serialized **identity** accumulator, and runs one iteration per unit of
the record's own count. Each iteration computes its target's suffix table from the raw edge
records and folds that target's entry into the accumulator carried from the targets before it.

What the runs below show, by computation: two targets each contributing something different, a
declared target whose entry is **empty** annihilating the accumulator, zero targets returning the
identity, and the bytes of the **next** rule coming back untouched. -/

/-- The entry: the record framed below the declaration records and the frozen edge store, with
the identity accumulator on the store stack and nothing else. -/
def rlentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat)
    (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .lp0 wStart (wska [] [] (storeSyms [maskToks (maskFor sts [])]) []
    (stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
      :: ((encRule r).map WSym.tok ++ trailer))) [] [] [] [] [])

/-- What the machine should leave: the targets' entries folded one at a time into the identity,
each selected out of that target's **own** suffix layer. -/
def rlexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat) :
    List (List Bool) :=
  r.targets.foldl
    (fun acc tg => foldMasks (selectStores (maskFor sts [Sum.inl tg.location])
      (nexp sts A tg.push)) acc) [maskFor sts []]

/-- And what those masks denote. -/
def rlsets (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat) :
    List (List (Nat ⊕ Nat)) :=
  (rlexp sts A r).map (maskOf sts)

/-- What we observe at the halt: the joined accumulator on the store stack, the record back with
its count exhausted, the declaration records and the frozen edge store in the frame, the trailer
untouched, and every borrowed stack empty. -/
def rlobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat)
    (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (rlentry sts A r trailer)).map fun c =>
    (c.l.isNone, c.stk WStk.str == storeSyms ((rlexp sts A r).map maskToks),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat r.source ++ encNat r.pop).map WSym.tok
          ++ ((encNat 0).map WSym.tok ++ trailer))),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-- Two targets, each with something different to say: the first pushes `[0]` and offers three
alternatives at its location, the second pushes `[1]` and offers one. -/
def lr2 : Rule Nat Nat := ⟨1, 0, [⟨1, [0]⟩, ⟨1, [1]⟩]⟩

/-- A rule with **no** targets. -/
def lr0 : Rule Nat Nat := ⟨1, 0, []⟩

/-- And one whose first target is **declared** but whose suffix entry is **empty**. -/
def lrA : Rule Nat Nat := ⟨1, 0, [⟨1, [1, 1]⟩, ⟨1, [1]⟩]⟩

/-! ### Two targets, each contributing

The suffix table of `[0]` gives the location `inl 1` three alternatives — `{inr 0}`,
`{inr 0, inr 1}` and the empty set — and that of `[1]` gives it one, `{inr 1}`. Folded in the
record's order from the identity: eleven thousand seven hundred and twenty-five transitions, and
two obligation sets. Both targets matter: the first alone would leave three sets, the second alone
one. -/

example : Obligation.leadSetsDp jstates lA2 (Sum.inl 1) [0]
    = [[Sum.inr 0], [Sum.inr 0, Sum.inr 1], []] := by decide

example : Obligation.leadSetsDp jstates lA2 (Sum.inl 1) [1] = [[Sum.inr 1]] := by decide

example : rlobs jstates lA2 lr2 [] 11725 = some (true, true, true, true) := by decide

example : rlsets jstates lA2 lr2 = [[Sum.inr 0, Sum.inr 1], [Sum.inr 1]] := by decide

/-- **And that is `Obligation.ruleSets`' own answer** — the rule semantics itself, not a parallel
specification. -/
example : Obligation.ruleSets jstates lA2 lr2 = [[Sum.inr 0, Sum.inr 1], [Sum.inr 1]] := by
  decide

/-! ### The next rule's bytes, untouched

The same run with the halt mark and two symbols of the rule store below the record: the **same**
count, and the trailer comes back. -/

example : rlobs jstates lA2 lr2 [WSym.hmark, WSym.sep, WSym.tok Tok.l] 11725
    = some (true, true, true, true) := by decide

/-! ### A declared target with an empty entry annihilates

Reading `[1, 1]` from the location `inl 1` leads nowhere — the table's entry there is empty — so
the fold has nothing to conjoin with and **no** obligation set survives, whatever the second
target offers: twelve thousand nine hundred and fourteen transitions and an empty answer. -/

example : Obligation.leadSetsDp jstates lA2 (Sum.inl 1) [1, 1] = [] := by decide

example : rlobs jstates lA2 lrA [] 12914 = some (true, true, true, true) := by decide

example : rlsets jstates lA2 lrA = [] := by decide

example : Obligation.ruleSets jstates lA2 lrA = [] := by decide

/-! ### Zero targets

The count is spent before any target is read: a hundred and fifty-two transitions — the frame dug
and handed back — and the carried identity comes out, which is `Obligation.joinStart`: the one
empty obligation set, so a rule with no targets proposes exactly one edge. -/

example : rlobs jstates lA2 lr0 [] 152 = some (true, true, true, true) := by decide

example : rlsets jstates lA2 lr0 = [[]] := by decide

example : Obligation.ruleSets jstates lA2 lr0 = [[]] := by decide

example : Obligation.joinStart jstates = [[]] := by decide

/-! ### The charges

One iteration per target, each charged at the record's own caps, then the count found spent. -/

example : targetLoopStepBound 11 57 4 = 178 := by decide

example : targetLoopHaltBound 11 57 4 = 154 := by decide

example : ruleSliceAccBound 11 57 8 2 3 6 = 219 := by decide

/-! ## The candidate records one rule proposes

The loop leaves a rule's obligation sets as masks; the serializer writes them out as the round's
own candidate edge records. What follows the record is what decides: the halt mark, or the end of
the frame, halts the loop exactly as above, and anything else — the next rule's first byte, or the
driver's own mark — asks for the records. -/

/-- Two targets whose fold leaves one set holding **both** tags of index 1. -/
def lrM : Rule Nat Nat := ⟨1, 0, [⟨1, []⟩, ⟨1, [1]⟩]⟩

/-- The entry: the record, the declaration records, the frozen edge store, the serialized
identity accumulator — and, at the head of what follows the record, the driver's own mark, which
is simply not the halt mark. -/
def xcentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat)
    (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .lp0 wStart (wska [] [] (storeSyms [maskToks (maskFor sts [])]) []
    (stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
      :: ((encRule r).map WSym.tok ++ WSym.pmark :: trailer))) [] [] [] [] [])

/-- The edges the machine should have written: one a mask, with the source tagged as a control
state, the symbol the rule pops, and the declarations the mask selects. -/
def xcexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  candEdges sts r.source r.pop (rlexp sts A r)

/-- What we observe where the serializer hands over to the driver: the candidate store on the
store stack, the record back with its count exhausted, the declaration records and the frozen
edge store in the frame, the mark and the trailer untouched, and every borrowed stack empty. -/
def xcobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat)
    (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (xcentry sts A r trailer)).map fun c =>
    (c.l == some WLbl.dr0, c.stk WStk.str == edgeStore (xcexp sts A r),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat r.source ++ encNat r.pop).map WSym.tok
          ++ (WSym.tok Tok.s :: WSym.pmark :: trailer))),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### Multiple masks, and the round's own candidates

The rule with two targets leaves two obligation sets, so the machine writes **two** records —
`⟨inl 1, 0, {inr 0, inr 1}⟩` and `⟨inl 1, 0, {inr 1}⟩` — in eleven thousand eight hundred and
eighty-three transitions. Those are exactly the edges `Saturation.satCandidates` proposes for that
rule, member for member: the original enumeration repeats one of them, which is why membership,
not list equality, is what the theorem states. -/

example : xcobs jstates lA2 lr2 [] 11883 = some (true, true, true, true) := by decide

example : xcexp jstates lA2 lr2
    = [⟨Sum.inl 1, 0, [Sum.inr 0, Sum.inr 1]⟩, ⟨Sum.inl 1, 0, [Sum.inr 1]⟩] := by decide

example : ((xcexp jstates lA2 lr2).all
      (fun e => e ∈ Saturation.satCandidates jstates ⟨[lr2]⟩ lA2))
    && ((Saturation.satCandidates jstates ⟨[lr2]⟩ lA2).all
      (fun e => e ∈ xcexp jstates lA2 lr2)) := by decide

/-! ### The next rule's bytes, untouched

The same run with two symbols below the serializer's mark: the **same** count, and the trailer
comes back. -/

example : xcobs jstates lA2 lr2 [WSym.sep, WSym.tok Tok.l] 11883
    = some (true, true, true, true) := by decide

/-! ### The empty obligation set is a record; no obligation set is no record

A rule with no targets proposes exactly one edge, whose obligation list is **empty** — one record,
with a zero target count — in two hundred and twenty-four transitions. A rule one of whose
declared targets has an empty suffix entry proposes **none**: the fold is annihilated, so the
store the machine leaves is empty. The two are different, and the records show it. -/

example : xcobs jstates lA2 lr0 [] 224 = some (true, true, true, true) := by decide

example : xcexp jstates lA2 lr0 = [⟨Sum.inl 1, 0, []⟩] := by decide

example : edgeStore (xcexp jstates lA2 lr0)
    = (encEdge ⟨Sum.inl 1, 0, []⟩).map WSym.tok ++ [WSym.sep] := by decide

example : xcobs jstates lA2 lrA [] 12930 = some (true, true, true, true) := by decide

example : xcexp jstates lA2 lrA = [] := by decide

example : edgeStore (xcexp jstates lA2 lrA) = [] := by decide

/-! ### Mixed tags at the same index

`jstates` declares both the control root of index 1 and the auxiliary state of index 1. A rule
whose fold selects **both** writes them both into one record, in declaration order, and the
encoding keeps them apart — `encState`'s tag is the first token of each. -/

example : xcobs jstates lA2 lrM [] 7095 = some (true, true, true, true) := by decide

example : xcexp jstates lA2 lrM = [⟨Sum.inl 1, 0, [Sum.inl 1, Sum.inr 1]⟩] := by decide

example : encState (Sum.inl 1) ≠ encState (Sum.inr 1) := by decide

example : ((xcexp jstates lA2 lrM).all
      (fun e => e ∈ Saturation.satCandidates jstates ⟨[lrM]⟩ lA2))
    && ((Saturation.satCandidates jstates ⟨[lrM]⟩ lA2).all
      (fun e => e ∈ xcexp jstates lA2 lrM)) := by decide

/-! ### The charges -/

example : candSetupBound 11 57 4 = 85 := by decide

example : candStepBound 11 3 4 = 75 := by decide

example : candFinishBound 4 9 = 17 := by decide

/-! ## The counted rule list, driven, and one whole round

The same machine, one level up: a whole system's rules run in turn against **one** frozen edge
store, with the records each rule proposes prepended to an accumulator the frame carries, and then
— when the round's mark says so — those records handed to the union loop that builds the round's
table. The input is the canonical counted encoding — `Encode.encListWith Encode.encRule` — with
nothing between one rule's bytes and the next: what ends a rule is its own target count.

The driver's entry keeps a **second copy** of the list, below everything it touches, so what comes
back is a canonically encoded rule list and a further round needs no fresh copy. -/

/-- A rule with one target, whose single obligation set is also one of `lr2`'s: two different
rules of the same system proposing the **same** candidate edge. -/
def lrB : Rule Nat Nat := ⟨1, 0, [⟨1, [1]⟩]⟩

/-- A rule popping a symbol **no** edge of `lA2` carries, with one target reading `[0]`: its
candidates are decided entirely by what the table says about reading `0` from `inl 1`, which is
what a round changes. -/
def lrE : Rule Nat Nat := ⟨1, 2, [⟨1, [0]⟩]⟩

/-- The entry: the declaration records, the frozen edge store, and the canonically encoded counted
rule list, with the mark that says what to do when the list is spent at the head of what follows
it and a trailer below that. The store stack is empty — the accumulator starts empty, and each
rule's own identity accumulator is written by the machine. -/
def rdentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (mk : WSym) (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .dv0 wStart (wska [] [] [] []
    (stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
      :: ((encListWith encRule sys.rules).map WSym.tok ++ WSym.ssep :: mk :: trailer)))
    [] [] [] [] [])

/-- The records the driver should leave: each rule's own, in the order the turns write them. -/
def rdexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  sys.rules.reverse.flatMap fun r => xcexp sts A r

/-- What we observe at the halt: the candidate store on the store stack, the declaration records
and the frozen edge store back in the frame with the list's count exhausted, the **kept rule
list** below them, the trailer untouched, and every borrowed stack empty. -/
def rdobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (mk : WSym) (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (rdentry sts A sys mk trailer)).map fun c =>
    (c.l.isNone, c.stk WStk.str == edgeStore (rdexp sts A sys),
      c.stk WStk.cand == stateStore sts ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: (WSym.tok Tok.s :: mk :: ((encListWith encRule sys.rules).map WSym.tok
          ++ WSym.ssep :: trailer))),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-- The table a whole round should leave: the round's candidates inserted, one record at a time,
into the table its own snapshot initialized. -/
def rndexp (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  insertAll (rdexp sts A sys) A.edges

/-- What we observe where the round hands over: the new table on the store stack, and in the
frame the declaration records, the **canonically encoded rule list** and the trailer — the next
round's entry with the table region missing. -/
def rndobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (rdentry sts A sys WSym.xmark trailer)).map fun c =>
    (c.l == some WLbl.over, c.stk WStk.str == edgeStore (rndexp sts A sys),
      c.stk WStk.cand == WSym.imark :: (stateStore sts ++ WSym.ssep
        :: ((encListWith encRule sys.rules).map WSym.tok
          ++ WSym.ssep :: WSym.xmark :: trailer)),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### An empty list

The count is spent before any rule is read: a hundred and sixty-seven transitions — the frame dug,
the count moved and kept, and the frame handed back — and an **empty** candidate store. A system
with no rules proposes nothing, which is not the same as a rule that proposes the empty obligation
set. -/

example : rdobs jstates lA2 ⟨[]⟩ WSym.hmark [] 167 = some (true, true, true, true) := by decide

example : rdexp jstates lA2 ⟨[]⟩ = [] := by decide

example : Saturation.satCandidates jstates ⟨[]⟩ lA2 = [] := by decide

/-! ### Two rules, each with something to say

`lr0` proposes one edge with an empty obligation list; `lr2` proposes two, whose obligation lists
are `{inr 0, inr 1}` and `{inr 1}`. Run as one system — one counted list, no separator between the
records — the driver writes all three, in the order the turns take them: the last rule first.
Twelve thousand eight hundred and nine transitions. -/

example : rdobs jstates lA2 ⟨[lr0, lr2]⟩ WSym.hmark [] 12809
    = some (true, true, true, true) := by decide

example : rdexp jstates lA2 ⟨[lr0, lr2]⟩
    = [⟨Sum.inl 1, 0, [Sum.inr 0, Sum.inr 1]⟩, ⟨Sum.inl 1, 0, [Sum.inr 1]⟩,
       ⟨Sum.inl 1, 0, []⟩] := by decide

/-- **And those are the round's candidates for the system**, member for member. -/
example : ((rdexp jstates lA2 ⟨[lr0, lr2]⟩).all
      (fun e => e ∈ Saturation.satCandidates jstates ⟨[lr0, lr2]⟩ lA2))
    && ((Saturation.satCandidates jstates ⟨[lr0, lr2]⟩ lA2).all
      (fun e => e ∈ rdexp jstates lA2 ⟨[lr0, lr2]⟩)) := by decide

/-- The machine's store is not the enumeration's **list**: the turns write the last rule first,
which is why the theorem is stated member for member. -/
example : rdexp jstates lA2 ⟨[lr0, lr2]⟩ ≠ Saturation.satCandidates jstates ⟨[lr0, lr2]⟩ lA2 := by
  decide

/-! ### Duplicate candidates across rules

Two rules can propose the **same** edge. The driver keeps both records — suppressing duplicates is
the union's business, not the driver's — and the store still has exactly the round's members: a
thousand and seventeen transitions. -/

example : rdobs jstates lA2 ⟨[lr0, lr0]⟩ WSym.hmark [] 1017
    = some (true, true, true, true) := by decide

example : rdexp jstates lA2 ⟨[lr0, lr0]⟩
    = [⟨Sum.inl 1, 0, []⟩, ⟨Sum.inl 1, 0, []⟩] := by decide

example : ((rdexp jstates lA2 ⟨[lr0, lr0]⟩).all
      (fun e => e ∈ Saturation.satCandidates jstates ⟨[lr0, lr0]⟩ lA2))
    && ((Saturation.satCandidates jstates ⟨[lr0, lr0]⟩ lA2).all
      (fun e => e ∈ rdexp jstates lA2 ⟨[lr0, lr0]⟩)) := by decide

/-! ### The kept list, and the trailer

The run above carries the rule list back canonically encoded and the trailer untouched, which the
observation checks. The same system with two symbols below the list costs the same. -/

example : rdobs jstates lA2 ⟨[lr0, lr0]⟩ WSym.hmark [WSym.sep, WSym.ssep] 1017
    = some (true, true, true, true) := by decide

/-! ## One whole round, from the list to the table

With the round's mark at the head of what the driver carries, the finish hands the records and the
snapshot to the union loop instead of halting: the candidates go onto the candidate stack in
order, the snapshot becomes the mutable table, and the declarations, the kept list and the trailer
ride below the loop's stop mark. -/

/-! ### An empty list, and an unchanged table

No candidates, so the round's table is the snapshot itself: a hundred and seventy-five
transitions. -/

example : rndobs jstates lA2 ⟨[]⟩ [] 175 = some (true, true, true, true) := by decide

example : rndexp jstates lA2 ⟨[]⟩ = lA2.edges := by decide

/-! ### Duplicate candidates, inserted once

`⟨[lr0, lr0]⟩` proposes `⟨inl 1, 0, ∅⟩` twice, and that edge is **already** in the snapshot: the
round's table is the snapshot, unchanged, in a thousand two hundred and sixty-nine transitions.
The second iteration reads the table the first one changed, which is why the records collapse. -/

example : rndobs jstates lA2 ⟨[lr0, lr0]⟩ [] 1269 = some (true, true, true, true) := by decide

example : rndexp jstates lA2 ⟨[lr0, lr0]⟩ = lA2.edges := by decide

/-! ### A genuinely new edge

`lr2`'s second obligation set is `{inr 1}`, and `⟨inl 1, 0, {inr 1}⟩` is **not** in the snapshot:
the round's table has seven edges where the snapshot had six, it is duplicate-free, and it is
exactly `Saturation.satStep`'s edge set — member for member — in thirteen thousand four hundred
and eighteen transitions. -/

example : rndobs jstates lA2 ⟨[lr0, lr2]⟩ [] 13418 = some (true, true, true, true) := by decide

example : (⟨Sum.inl 1, 0, [Sum.inr 1]⟩ : Edge (Nat ⊕ Nat) Nat) ∉ lA2.edges := by decide

example : (⟨Sum.inl 1, 0, [Sum.inr 1]⟩ : Edge (Nat ⊕ Nat) Nat)
    ∈ rndexp jstates lA2 ⟨[lr0, lr2]⟩ := by decide

example : (rndexp jstates lA2 ⟨[lr0, lr2]⟩).length = 7 ∧ lA2.edges.length = 6 := by decide

example : (rndexp jstates lA2 ⟨[lr0, lr2]⟩).Nodup := by decide

/-- **And the round's table is `Saturation.satStep`'s edge set**, member for member. -/
example : ((rndexp jstates lA2 ⟨[lr0, lr2]⟩).all
      (fun e => e ∈ (Saturation.satStep jstates ⟨[lr0, lr2]⟩ lA2).edges))
    && ((Saturation.satStep jstates ⟨[lr0, lr2]⟩ lA2).edges.all
      (fun e => e ∈ rndexp jstates lA2 ⟨[lr0, lr2]⟩)) := by decide

/-! ### The trailer, untouched

The same round with two symbols below the kept list: the **same** count, and the trailer comes
back below the round's mark, where the next round's entry reads it. -/

example : rndobs jstates lA2 ⟨[lr0, lr2]⟩ [WSym.sep, WSym.ssep] 13418
    = some (true, true, true, true) := by decide

/-! ### The snapshot is frozen: what a second round would add

Generation reads the **snapshot**, not the table the round is building. `lrE` pops a symbol no
edge of `lA2` carries and reads `[0]` from `inl 1`, so its candidates are decided entirely by what
the table says about that — and `lr2` adds `⟨inl 1, 0, {inr 1}⟩` to it in the round above.

Against the snapshot, `lrE` proposes three edges; against the table **after** one round it
proposes a fourth, `⟨inl 1, 2, {inr 1}⟩`, which is in neither the snapshot nor the first round's
candidates. One round is one generation against one frozen table: that fourth edge is what a
second round is for, and nothing above claims it. -/

example : Saturation.satCandidates jstates ⟨[lrE]⟩ lA2
    = [⟨Sum.inl 1, 2, [Sum.inr 0]⟩, ⟨Sum.inl 1, 2, [Sum.inr 0, Sum.inr 1]⟩,
       ⟨Sum.inl 1, 2, []⟩] := by decide

example : (⟨Sum.inl 1, 2, [Sum.inr 1]⟩ : Edge (Nat ⊕ Nat) Nat)
    ∈ Saturation.satCandidates jstates ⟨[lrE]⟩ (Saturation.satStep jstates ⟨[lr2]⟩ lA2) := by
  decide

example : (⟨Sum.inl 1, 2, [Sum.inr 1]⟩ : Edge (Nat ⊕ Nat) Nat)
    ∉ Saturation.satCandidates jstates ⟨[lrE]⟩ lA2 := by decide

example : (⟨Sum.inl 1, 2, [Sum.inr 1]⟩ : Edge (Nat ⊕ Nat) Nat)
    ∉ (Saturation.satStep jstates ⟨[lr2]⟩ lA2).edges := by decide

/-! ### The charges

The entry — which also writes the kept copy — then one turn a rule, the list found spent, the
round's transfer, and the union. -/

example : ruleListSetupBound 11 57 20 2 = 132 := by decide

example : ruleListStepBound 11 57 20 2 9 4 = 219 := by decide

example : ruleListDigBound 9 18 = 41 := by decide

example : ruleListHaltBound 11 57 18 = 96 := by decide

example : roundTransferBound 11 57 18 20 = 141 := by decide

/-! ## The bounded iteration, round after round

With the round's table carried back into the frame and a count carried below the round's mark,
the machine runs **exactly** as many rounds as that count holds. Each round reads the table the
previous one left — from the frame, as its own frozen snapshot — so what the iteration computes is
`Saturation.saturate`.

The count is supplied encoded, as data: these runs claim the rounds they are given, nothing
more. -/

/-- A rule popping a symbol `lA2` **does** carry, with no targets: it proposes one edge that the
snapshot lacks, and that edge is what the next round's lead sets can use. -/
def lrP : Rule Nat Nat := ⟨1, 1, []⟩

/-- And a rule popping a symbol no edge carries, reading that same letter: in the first round it
sees only `lA2`'s own `⟨inl 1, 1, {inr 1}⟩`, and in the second it also sees what `lrP` added. -/
def lrQ : Rule Nat Nat := ⟨1, 2, [⟨1, [1]⟩]⟩

/-- The entry: the input table on the store stack, and in the frame the declaration records, the
system's canonically encoded rule list, the round's mark, the carried count and the trailer. -/
def itentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (k : Nat) (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .it0 wStart (wsk [] [] (edgeStore A.edges) []
    (iterFrame sts sys ((encNat k).map WSym.tok) trailer) [])

/-- The table the machine should hold after `k` rounds: each round's candidates inserted, one
record at a time, into the table the round read. -/
def ittbl (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat) :
    Nat → Automaton (Nat ⊕ Nat) Nat
  | 0 => A
  | k + 1 =>
      ⟨insertAll (rdexp sts (ittbl sts A sys k) sys) (ittbl sts A sys k).edges, A.final⟩

/-- What we observe at the halt: the last round's table on the store stack, and the frame — the
declarations, the one encoded rule list, the round's mark, the spent count and the trailer —
handed back exactly as it came. -/
def itobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (k : Nat) (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (itentry sts A sys k trailer)).map fun c =>
    (c.l.isNone, c.stk WStk.str == edgeStore (ittbl sts A sys k).edges,
      c.stk WStk.cand == iterFrame sts sys ((encNat 0).map WSym.tok) trailer,
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### Zero fuel: no round

The count is found spent before anything is read: seventy-nine transitions — the frame dug and
handed back — and the table is the input's, untouched. Zero rounds is `Saturation.saturate … 0`,
which is the automaton itself. -/

example : itobs jstates lA2 ⟨[lr0, lr2]⟩ 0 [] 79 = some (true, true, true, true) := by decide

example : (ittbl jstates lA2 ⟨[lr0, lr2]⟩ 0).edges = lA2.edges := by decide

example : (Saturation.saturate jstates ⟨[lr0, lr2]⟩ lA2 0).edges = lA2.edges := by decide

/-! ### One round

The same system for one round: thirteen thousand six hundred and ninety-three transitions, and
the table the single round leaves — `Saturation.saturate … 1`, member for member. -/

example : itobs jstates lA2 ⟨[lr0, lr2]⟩ 1 [] 13693 = some (true, true, true, true) := by decide

example : ((ittbl jstates lA2 ⟨[lr0, lr2]⟩ 1).edges.all
      (fun e => e ∈ (Saturation.saturate jstates ⟨[lr0, lr2]⟩ lA2 1).edges))
    && ((Saturation.saturate jstates ⟨[lr0, lr2]⟩ lA2 1).edges.all
      (fun e => e ∈ (ittbl jstates lA2 ⟨[lr0, lr2]⟩ 1).edges)) := by decide

/-! ### Two rounds, and the edge the first must not see

`lrP` proposes `⟨inl 1, 1, ∅⟩`, which `lA2` lacks. `lrQ` reads that same letter from `inl 1`, so
its candidates depend on what the table says about it — and in the **first** round the table is
the frozen snapshot, where the only such edge is `⟨inl 1, 1, {inr 1}⟩`. So the first round
proposes `⟨inl 1, 2, {inr 1}⟩` and **not** `⟨inl 1, 2, ∅⟩`; the second round, reading the table
the first one left, proposes it.

One round: seven thousand and nine transitions. Two: fifteen thousand three hundred and
sixty-six — and the delayed edge is there. -/

example : itobs jstates lA2 ⟨[lrP, lrQ]⟩ 1 [] 7009 = some (true, true, true, true) := by decide

example : itobs jstates lA2 ⟨[lrP, lrQ]⟩ 2 [] 15366 = some (true, true, true, true) := by decide

/-- The delayed edge is **not** in the machine's table after one round, -/
example : (⟨Sum.inl 1, 2, []⟩ : Edge (Nat ⊕ Nat) Nat)
    ∉ (ittbl jstates lA2 ⟨[lrP, lrQ]⟩ 1).edges := by decide

/-- and it **is** there after two. -/
example : (⟨Sum.inl 1, 2, []⟩ : Edge (Nat ⊕ Nat) Nat)
    ∈ (ittbl jstates lA2 ⟨[lrP, lrQ]⟩ 2).edges := by decide

/-- Which is exactly what the semantics says: the snapshot's own round proposes it in round two,
not in round one. -/
example : (⟨Sum.inl 1, 2, []⟩ : Edge (Nat ⊕ Nat) Nat)
    ∉ (Saturation.saturate jstates ⟨[lrP, lrQ]⟩ lA2 1).edges := by decide

example : (⟨Sum.inl 1, 2, []⟩ : Edge (Nat ⊕ Nat) Nat)
    ∈ (Saturation.saturate jstates ⟨[lrP, lrQ]⟩ lA2 2).edges := by decide

/-- And the machine's two-round table is `Saturation.saturate … 2`, member for member. -/
example : ((ittbl jstates lA2 ⟨[lrP, lrQ]⟩ 2).edges.all
      (fun e => e ∈ (Saturation.saturate jstates ⟨[lrP, lrQ]⟩ lA2 2).edges))
    && ((Saturation.saturate jstates ⟨[lrP, lrQ]⟩ lA2 2).edges.all
      (fun e => e ∈ (ittbl jstates lA2 ⟨[lrP, lrQ]⟩ 2).edges)) := by decide

example : (ittbl jstates lA2 ⟨[lrP, lrQ]⟩ 2).edges.Nodup := by decide

/-! ### The trailer, untouched

The same one-round run with two symbols below the carried count: the **same** count, and the
trailer comes back where the next round's entry reads it. -/

example : itobs jstates lA2 ⟨[lrP, lrQ]⟩ 1 [WSym.sep, WSym.ssep] 7009
    = some (true, true, true, true) := by decide

/-! ### The charges

One dig, one rebuild, one whole round and the union loop's own dispatch per unit of the carried
count, then the count found spent. -/

example : iterDigBound 11 20 = 35 := by decide

example : iterStepBound 11 20 57 = 152 := by decide

example : iterStopBound 11 20 = 36 := by decide

example : satIterBound 11 20 57 14000 2 = 28447 := by decide

/-! ## The fuel, computed on the machine

The saturation loop reads its round count off the frame. These runs **compute** that count from
the canonical data the instance carries — the declaration records and the encoded letter records —
and hand it to the loop: the declarations and the letters are counted off their own records, the
accumulator is doubled once a declaration, and two multiplication loops finish the product
`|states| · (|letters| · 2 ^ |states|)`, which is
`Saturation.satClosed_saturate_of_le`'s own round bound.

The letter scope is a **canonical counted letter region** (`letterStore`), part of the prepared
query data, handed back below everything the rounds touch. Reading it out of a raw query is the
validator's job and is not done here. -/

/-- One declared state, so the exponential factor is two. -/
def fstates : List (Nat ⊕ Nat) := [Sum.inr 0]

/-- An empty table: everything the rounds hold, they derived. -/
def faut : Automaton (Nat ⊕ Nat) Nat := { edges := [], final := [Sum.inr 0] }

/-- One rule with no targets: it proposes one edge, with an empty obligation list. -/
def fsys : System Nat Nat := ⟨[⟨0, 0, []⟩]⟩

/-- The entry: the prepared canonical query regions, and **no fuel**. -/
def fqentry (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (letters : List Nat) (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .fg0 wStart (wska [] [] [] [] (genFrame sts sys A letters trailer) [] [] [] [] [])

/-- The count the generator should write. -/
def gfuel (sts : List (Nat ⊕ Nat)) (letters : List Nat) : Nat :=
  sts.length * (letters.length * 2 ^ sts.length)

/-- What we observe where the generator hands over: the count written where the saturation loop
reads it, the snapshot on the store stack, the letter records back below the count. -/
def fgobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (letters : List Nat) (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (fqentry sts A sys letters trailer)).map fun c =>
    (c.l == some WLbl.it0, c.stk WStk.str == edgeStore A.edges,
      c.stk WStk.cand == iterFrame sts sys ((encNat (gfuel sts letters)).map WSym.tok)
        (letterStore letters ++ WSym.ssep :: trailer),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-- And what we observe at the halt: the saturated store on the store stack, the frame with the
count spent. -/
def fqobs (sts : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (sys : System Nat Nat)
    (letters : List Nat) (trailer : List WSym) (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (fqentry sts A sys letters trailer)).map fun c =>
    (c.l.isNone,
      c.stk WStk.str == edgeStore (ittbl sts A sys (gfuel sts letters)).edges,
      c.stk WStk.cand == iterFrame sts sys ((encNat 0).map WSym.tok)
        (letterStore letters ++ WSym.ssep :: trailer),
      c.stk WStk.key == [] && c.stk WStk.kbk == [] && c.stk WStk.sbk == []
        && c.stk WStk.cbk == [] && c.stk WStk.out == [] && c.stk WStk.obk == []
        && c.stk WStk.npre == [] && c.stk WStk.pbk == [])

/-! ### An empty factor

No letters: the first multiplication copies nothing, the second multiplies zero, and the count the
generator writes is **zero** — fifty-four transitions, and the loop that follows runs no round at
all. The doubling still happened: `2 ^ 1` is on the accumulator when the letter count is found
spent. -/

example : gfuel fstates [] = 0 := by decide

example : fgobs fstates faut fsys [] [] 54 = some (true, true, true, true) := by decide

example : fqobs fstates faut fsys [] [] 79 = some (true, true, true, true) := by decide

/-- No **declarations** is the other empty factor: nothing to double and nothing to multiply
by — forty-two transitions to a zero count. -/
example : gfuel [] [0] = 0 := by decide

example : fgobs [] faut fsys [0] [] 42 = some (true, true, true, true) := by decide

example : fqobs [] faut fsys [0] [] 61 = some (true, true, true, true) := by decide

/-! ### A nontrivial factor

One declaration and one letter: the doubling gives `2`, the first multiplication `1 · 2`, the
second `1 · (1 · 2)` — a count of **two**, written in seventy-three transitions. The loop then runs
two rounds on an **empty** table: the first derives `⟨inl 0, 0, ∅⟩`, the second adds nothing, and
six hundred and thirteen transitions after the start the store is saturated. -/

example : gfuel fstates [0] = 2 := by decide

example : fgobs fstates faut fsys [0] [] 73 = some (true, true, true, true) := by decide

example : fqobs fstates faut fsys [0] [] 613 = some (true, true, true, true) := by decide

example : (ittbl fstates faut fsys 2).edges = [⟨Sum.inl 0, 0, []⟩] := by decide

/-- And that store is `Saturation.saturate` at the generated count, member for member. -/
example : ((ittbl fstates faut fsys (gfuel fstates [0])).edges.all
      (fun e => e ∈ (Saturation.saturate fstates fsys faut (gfuel fstates [0])).edges))
    && ((Saturation.saturate fstates fsys faut (gfuel fstates [0])).edges.all
      (fun e => e ∈ (ittbl fstates faut fsys (gfuel fstates [0])).edges)) := by decide

/-- A further round would add nothing: the count was sufficient, and no stability test was
run. -/
example : ((Saturation.satStep fstates fsys
      (Saturation.saturate fstates fsys faut (gfuel fstates [0]))).edges.all
    (fun e => e ∈ (Saturation.saturate fstates fsys faut (gfuel fstates [0])).edges)) := by
  decide

/-! ### The trailer, untouched

The same query with two symbols below the letter records: the **same** count, and the trailer
comes back. -/

example : fqobs fstates faut fsys [0] [WSym.sep, WSym.ssep] 613
    = some (true, true, true, true) := by decide

/-! ### The charges

The digs, the doubling, the two multiplications, and the frame built with the count in it. -/

example : fuelDigBound 11 57 20 9 = 101 := by decide

example : fuelDoubleBound 3 = 34 := by decide

example : fuelMulBound 8 2 = 39 := by decide

example : fuelFrameBound 11 57 20 9 48 = 155 := by decide

example : fuelGenBound 4 0 6 3 1 1 = 85 := by decide

/-! ## The acceptance decision

After saturation, a query is one question: reading the initial stack word from the initial control
state, is some obligation set **entirely final**? The suffix table holds those sets as masks, one
slot per declaration; these runs decide the slot.

Nothing is handed to the machine as a mask or an answer: the final mask is written by the same
writer the edge machinery uses, from the **final-state declarations**, and the answer is the token
the machine halts with on the key stack — `s` accepted, `u` rejected. -/

/-- Two declarations, of which the first is final. -/
def astates : List (Nat ⊕ Nat) := [Sum.inr 0, Sum.inr 1]

/-- The final-state declarations, canonically encoded like any other. -/
def afinals : List (Nat ⊕ Nat) := [Sum.inr 0]

/-- The entry: the final-state declarations on the store stack, the declaration records and the
acceptance mark on the frame, and below them the initial state's obligation entry and a
trailer. -/
def acentry (sts finals : List (Nat ⊕ Nat)) (ms : List (List Bool)) (trailer : List WSym) :
    TM2.Cfg wAlph WLbl WSt :=
  wcfg .c0 wStart (wska [] [] (stateStore finals) []
    (stateStore sts ++ WSym.ssep :: WSym.ymark
      :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: trailer)) [] [] [] [] [])

/-- What we observe at the halt: the answer on the key stack, the final-state declarations and
the trailer preserved, and every borrowed stack empty. -/
def acobs (sts finals : List (Nat ⊕ Nat)) (ms : List (List Bool)) (trailer : List WSym)
    (n : Nat) : Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (acentry sts finals ms trailer)).map fun c =>
    (c.l.isNone,
      c.stk WStk.key == [bitSym (decide (∃ m ∈ ms, ∀ q ∈ maskOf sts m, q ∈ finals))],
      c.stk WStk.cand == trailer && c.stk WStk.str == stateStore finals,
      c.stk WStk.kbk == [] && c.stk WStk.sbk == [] && c.stk WStk.cbk == []
        && c.stk WStk.out == [] && c.stk WStk.obk == [] && c.stk WStk.npre == []
        && c.stk WStk.pbk == [])

/-! ### Accepted, and rejected

One obligation set holding only the final declaration is accepted in ninety-five transitions; one
holding the non-final declaration is rejected in ninety-nine — the extra steps are the final mask
being put back for a next set that is not there. -/

example : acobs astates afinals [maskFor astates [Sum.inr 0]] [] 95
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 95 (acentry astates afinals [maskFor astates [Sum.inr 0]] [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.s] := by decide

example : acobs astates afinals [maskFor astates [Sum.inr 1]] [] 99
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 99 (acentry astates afinals [maskFor astates [Sum.inr 1]] [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.u] := by decide

/-! ### An empty obligation set, against no entry at all

The empty obligation set has no set bits, so nothing is required of it: **accepted**. An entry
with no sets at all is **rejected**. That distinction is the whole difference between "one
choice, demanding nothing" and "no choices", and the machine makes it. -/

example : acobs astates afinals [maskFor astates []] [] 95
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 95 (acentry astates afinals [maskFor astates []] [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.s] := by decide

example : acobs astates afinals [] [] 93 = some (true, true, true, true) := by decide

example : (runSteps wProgram 93 (acentry astates afinals [] [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.u] := by decide

/-- And a second set is tried when the first fails: rejected, then accepted. -/
example : acobs astates afinals [maskFor astates [Sum.inr 1], maskFor astates []] [] 101
    = some (true, true, true, true) := by decide

/-! ### The empty word

Reading nothing from a state leaves that state itself as the only obligation, so the empty word is
accepted exactly when the state is final — and that is what the slot the pass decides says. -/

example : Obligation.leadSetsDp astates ⟨[], afinals⟩ (Sum.inr 0) ([] : List Nat)
    = [[Sum.inr 0]] := by decide

example : acobs astates afinals [maskFor astates [Sum.inr 0]] [] 95
    = some (true, true, true, true) := by decide

/-! ### The trailer, untouched

The same decision with two symbols below the entry: the **same** count, and the trailer comes
back. -/

example : acobs astates afinals [maskFor astates [Sum.inr 0]] [WSym.sep, WSym.ssep] 95
    = some (true, true, true, true) := by decide

/-! ### A query whose answer saturation decides

`lA2` reading the letter `1` from the control root `inl 1` leads to `{inr 1}`, which is not final:
**rejected**. One round of the system `⟨[lrP]⟩` adds `⟨inl 1, 1, ∅⟩`, so the same reading also
leads to the **empty** obligation set — and the same pass, on the slot of the saturated table,
**accepts**. The answer is a fact about the table saturation produced, not about the query's
syntax. -/

example : Saturation.acceptsCheck lA2 (Sum.inl 1) [1] = false := by decide

example : Saturation.acceptsCheck (Saturation.satStep jstates ⟨[lrP]⟩ lA2) (Sum.inl 1) [1]
    = true := by decide

example : Obligation.leadSetsDp jstates lA2 (Sum.inl 1) [1] = [[Sum.inr 1]] := by decide

example : Obligation.leadSetsDp jstates (Saturation.satStep jstates ⟨[lrP]⟩ lA2) (Sum.inl 1) [1]
    = [[], [Sum.inr 1]] := by decide

example : acobs jstates lA2.final
      ((Obligation.leadSetsDp jstates lA2 (Sum.inl 1) [1]).map (maskFor jstates)) [] 152
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 152 (acentry jstates lA2.final
      ((Obligation.leadSetsDp jstates lA2 (Sum.inl 1) [1]).map (maskFor jstates)) [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.u] := by decide

example : acobs jstates lA2.final
      ((Obligation.leadSetsDp jstates (Saturation.satStep jstates ⟨[lrP]⟩ lA2)
        (Sum.inl 1) [1]).map (maskFor jstates)) [] 155
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 155 (acentry jstates lA2.final
      ((Obligation.leadSetsDp jstates (Saturation.satStep jstates ⟨[lrP]⟩ lA2)
        (Sum.inl 1) [1]).map (maskFor jstates)) [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.s] := by decide

/-! ### The charges -/

example : acceptStepBound 3 = 8 := by decide

example : acceptBound 3 2 9 = 50 := by decide

/-! ## The word run, coupled to the acceptance decision

The word machinery leaves the **whole** suffix table on the store stack. These runs start where it
finishes and end at the answer: the machine writes the one-state mask of the canonical encoded
initial control tag, scans the layer with it, keeps the one store the mask sets, and decides that
store.

Nothing is handed over as an index, a slot or a mask. The tag is compared as a **record**, so the
runs below include two declarations with the same index and different tags. -/

/-- The entry: exactly the configuration the word driver's finish reaches — the suffix table on
the store stack, the declaration records parked on both sides, the frozen edge store in hand — with
the coupling's mark, the encoded initial control tag, the final-state declarations and a trailer on
the frame. -/
def cpentry (sts finals : List (Nat ⊕ Nat)) (q0 : Nat ⊕ Nat) (tbl : List WSym)
    (stores : List (List (List Bool))) (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .g18 wStart (wska [] (stateStore sts).reverse (layerSyms stores) (stateStore sts).reverse
    (WSym.zmark :: (stateStore [q0] ++ WSym.ssep :: (stateStore finals ++ WSym.ssep :: trailer)))
    [] [] tbl.reverse [] [])

/-- What we observe at the halt: the answer on the key stack — read off the store the tag's own
mask **selects**, not off a slot we chose — the final-state declarations and the trailer preserved,
and every borrowed stack empty, the frozen edge store included. -/
def cpobs (sts finals : List (Nat ⊕ Nat)) (q0 : Nat ⊕ Nat) (tbl : List WSym)
    (stores : List (List (List Bool))) (trailer : List WSym) (n : Nat) :
    Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (cpentry sts finals q0 tbl stores trailer)).map fun c =>
    (c.l.isNone,
      c.stk WStk.key
        == [bitSym (decide (∃ m ∈ (selectStores (maskFor sts [q0]) stores).flatten,
              ∀ q ∈ maskOf sts m, q ∈ finals))],
      c.stk WStk.cand == trailer && c.stk WStk.str == stateStore finals,
      c.stk WStk.kbk == [] && c.stk WStk.sbk == [] && c.stk WStk.cbk == []
        && c.stk WStk.out == [] && c.stk WStk.obk == [] && c.stk WStk.npre == []
        && c.stk WStk.pbk == [])

/-- A layer whose two slots disagree: the first demands the non-final declaration, the second the
final one. -/
def cstores : List (List (List Bool)) :=
  [[maskFor astates [Sum.inr 1]], [maskFor astates [Sum.inr 0]]]

/-! ### A slot that is not the first

`inr 1` is the **second** declaration, so its slot is the second store — which accepts. The same
layer read from `inr 0` takes the first store, which rejects. The two answers differ on one layer,
so the selection is doing the work. -/

example : selectStores (maskFor astates [Sum.inr 1]) cstores
    = [[maskFor astates [Sum.inr 0]]] := by decide

example : selectStores (maskFor astates [Sum.inr 0]) cstores
    = [[maskFor astates [Sum.inr 1]]] := by decide

example : cpobs astates afinals (Sum.inr 1) [WSym.sep] cstores [] 304
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 304 (cpentry astates afinals (Sum.inr 1) [WSym.sep] cstores [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.s] := by decide

example : cpobs astates afinals (Sum.inr 0) [WSym.sep] cstores [] 303
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 303 (cpentry astates afinals (Sum.inr 0) [WSym.sep] cstores [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.u] := by decide

/-! ### Two declarations at the same index

`inl 1` and `inr 1` are different declarations with the same index. Their encodings differ, and
the mask writer compares encoded records, so the tag `inr 1` selects the second slot and the tag
`inl 1` the first — opposite answers from one layer. An index-keyed selection could not tell them
apart. -/

/-- A control root and a state, both numbered one. -/
def estates : List (Nat ⊕ Nat) := [Sum.inl 1, Sum.inr 1]

/-- Of which only the state is final. -/
def efinals : List (Nat ⊕ Nat) := [Sum.inr 1]

/-- Each declaration's slot demands that declaration. -/
def estores : List (List (List Bool)) :=
  [[maskFor estates [Sum.inl 1]], [maskFor estates [Sum.inr 1]]]

example : encState (Sum.inl 1) ≠ encState (Sum.inr 1) := by decide

example : maskFor estates [Sum.inl 1] = [true, false] := by decide

example : maskFor estates [Sum.inr 1] = [false, true] := by decide

example : cpobs estates efinals (Sum.inr 1) [] estores [] 329
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 329 (cpentry estates efinals (Sum.inr 1) [] estores [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.s] := by decide

example : cpobs estates efinals (Sum.inl 1) [] estores [] 333
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 333 (cpentry estates efinals (Sum.inl 1) [] estores [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.u] := by decide

/-! ### The empty word

The base layer is the suffix table of the empty word: every declaration leads to itself and
nothing else. So the answer is whether the initial declaration is final — accepted from `inr 0`,
rejected from `inr 1` — and the machine reads it off the base layer's own slots. -/

example : layerStores astates (Obligation.baseTable astates)
    = [[maskFor astates [Sum.inr 0]], [maskFor astates [Sum.inr 1]]] := by decide

example : cpobs astates afinals (Sum.inr 0) []
      (layerStores astates (Obligation.baseTable astates)) [] 298
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 298 (cpentry astates afinals (Sum.inr 0) []
      (layerStores astates (Obligation.baseTable astates)) [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.s] := by decide

example : cpobs astates afinals (Sum.inr 1) []
      (layerStores astates (Obligation.baseTable astates)) [] 307
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 307 (cpentry astates afinals (Sum.inr 1) []
      (layerStores astates (Obligation.baseTable astates)) [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.u] := by decide

/-! ### Accepted and rejected on the same automaton

`lA2` reading the letter `1` from the control root `inl 1`: the real suffix table
`Obligation.leadTable` of that word, selected and decided on the machine, **rejects**. One
saturation round of the system `⟨[lrP]⟩` adds `⟨inl 1, 1, ∅⟩`, and the same word's table on the
saturated automaton **accepts**. One tag, one word, one pass; the answer is a fact about the
table. -/

example : Saturation.acceptsCheck lA2 (Sum.inl 1) [1] = false := by decide

example : Saturation.acceptsCheck (Saturation.satStep jstates ⟨[lrP]⟩ lA2) (Sum.inl 1) [1]
    = true := by decide

example : cpobs jstates lA2.final (Sum.inl 1) (edgeStore lA2.edges)
      (layerStores jstates (Obligation.leadTable jstates lA2 [1])) [] 508
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 508 (cpentry jstates lA2.final (Sum.inl 1) (edgeStore lA2.edges)
      (layerStores jstates (Obligation.leadTable jstates lA2 [1])) [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.u] := by decide

example : cpobs jstates lA2.final (Sum.inl 1) (edgeStore lA2.edges)
      (layerStores jstates
        (Obligation.leadTable jstates (Saturation.satStep jstates ⟨[lrP]⟩ lA2) [1])) [] 527
    = some (true, true, true, true) := by decide

example : (runSteps wProgram 527 (cpentry jstates lA2.final (Sum.inl 1) (edgeStore lA2.edges)
      (layerStores jstates
        (Obligation.leadTable jstates (Saturation.satStep jstates ⟨[lrP]⟩ lA2) [1])) [])).map
    (fun c => c.stk WStk.key) = some [WSym.tok Tok.s] := by decide

/-! ### The trailer, untouched

The same selection and the same decision with two symbols below the frame: the **same** count, and
the trailer comes back. -/

example : cpobs astates afinals (Sum.inr 1) [WSym.sep] cstores [WSym.sep, WSym.ssep] 304
    = some (true, true, true, true) := by decide

/-! ### The charges -/

example : coupleSelBound 6 2 = 9 := by decide

example : coupleMoveBound 2 6 1 4 6 4 = 120 := by decide

/-! ## The prepared query, end to end

One run, from the canonical query regions to the answer: the count computed from the declaration
and letter records, that many saturation rounds, the saturated table moved into the word driver's
edge region, the word turned around, the base layer built, the suffix table computed, the initial
state's slot selected by the control tag and decided.

Nothing in the entry is something the machine should compute — no fuel, no saturated table, no base
layer, no reversed word, no slot, no mask, no answer. The runs below show the two things that
matter: an answer that **only saturation can give**, and a run that genuinely **rejects**. -/

/-- One declaration: the control root. -/
def qstates : List (Nat ⊕ Nat) := [Sum.inl 0]

/-- One rule, popping the one letter and pushing nothing: it derives the edge
`⟨inl 0, 0, ∅⟩` — the empty obligation set. -/
def qsys : System Nat Nat := ⟨[⟨0, 0, []⟩]⟩

/-- The input automaton has **no edges and no final states**. Every answer below is therefore the
saturation's. -/
def qA : Automaton (Nat ⊕ Nat) Nat := ⟨[], []⟩

/-- And one letter, which is the letter scope the count is computed from. -/
def qlet : List Nat := [0]

/-- The entry: the prepared query's own frame, and the machine's initial state. -/
def pqentry (word : List Nat) (trailer : List WSym) : TM2.Cfg wAlph WLbl WSt :=
  wcfg .fg0 wStart (wska [] [] [] []
    (queryFrame qstates qsys qA qlet (Sum.inl 0) word trailer) [] [] [] [] [])

/-- What we observe at the halt: the answer on the key stack — compared against
`Saturation.acceptsCheck` on the **saturated** automaton, at the count the machine itself wrote —
the final-state declarations and the trailer preserved, and every borrowed stack empty. -/
def pqobs (word : List Nat) (trailer : List WSym) (n : Nat) :
    Option (Bool × Bool × Bool × Bool) :=
  (runSteps wProgram n (pqentry word trailer)).map fun c =>
    (c.l.isNone,
      c.stk WStk.key
        == [bitSym (Saturation.acceptsCheck (Saturation.saturate qstates qsys qA
              (qstates.length * (qlet.length * 2 ^ qstates.length))) (Sum.inl 0) word)],
      c.stk WStk.cand == trailer && c.stk WStk.str == stateStore qA.final,
      c.stk WStk.kbk == [] && c.stk WStk.sbk == [] && c.stk WStk.cbk == []
        && c.stk WStk.out == [] && c.stk WStk.obk == [] && c.stk WStk.npre == []
        && c.stk WStk.pbk == [])

/-! ### The count the machine writes, and the table it reaches -/

example : qstates.length * (qlet.length * 2 ^ qstates.length) = 2 := by decide

example : (Saturation.saturate qstates qsys qA 2).edges
    = [⟨Sum.inl 0, 0, []⟩] := by decide

/-! ### An answer only saturation can give

The input automaton accepts nothing: it has no edges. The rule derives `⟨inl 0, 0, ∅⟩`, and reading
the one-letter stack word `[0]` from the control root along that edge demands **nothing** — the
empty obligation set — so the saturated automaton accepts. The machine, given no fuel and no table,
reaches that answer in 1318 transitions. -/

example : Saturation.acceptsCheck qA (Sum.inl 0) [0] = false := by decide

example : Saturation.acceptsCheck (Saturation.saturate qstates qsys qA 2) (Sum.inl 0) [0]
    = true := by decide

example : pqobs [0] [] 1318 = some (true, true, true, true) := by decide

example : (runSteps wProgram 1318 (pqentry [0] [])).map (fun c => c.stk WStk.key)
    = some [WSym.tok Tok.s] := by decide

/-! ### And a run that rejects

The **empty** stack word asks whether the control root is final, and it is not: the automaton has
no final states and saturation adds none. The same machine, the same frame shape, 935
transitions — and `u`. -/

example : Saturation.acceptsCheck (Saturation.saturate qstates qsys qA 2) (Sum.inl 0)
    ([] : List Nat) = false := by decide

example : pqobs [] [] 935 = some (true, true, true, true) := by decide

example : (runSteps wProgram 935 (pqentry [] [])).map (fun c => c.stk WStk.key)
    = some [WSym.tok Tok.u] := by decide

/-! ### The trailer, untouched

The same query with two symbols below the frame: the **same** count, and the trailer comes
back. -/

example : pqobs [0] [WSym.sep, WSym.ssep] 1318 = some (true, true, true, true) := by decide

/-! ### The charges -/

example : queryMoveBound 2 1 6 3 = 31 := by decide

example : satRoundsBound 2 6 1 100 2 = 260 := by decide

end Silmaril.Computability.Pds.Store.Examples



