module

public import Silmaril.Computability.Pds.Pack.Thms
public import Silmaril.Computability.Pds.Raw.Examples

/-!
# Raw query packing, run in the kernel

The kernel executes `packProgram` on actual `Encode.encQuery` bits — not on a Lean-produced
region — and checks the records it writes, the bits it leaves, where it stops and where it
rejects. Each probe steps the real `Turing.TM2.step` until the machine halts or reaches the rule
list's entry, the continuation this tranche hands over to.
-/

set_option maxRecDepth 20000

@[expose] public section

namespace Silmaril.Computability.Pds.Pack.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-- The rule list's entry: where this tranche hands over. -/
def ruleEntry : PLbl := .q (.lst .rules .l1)

/-- Step the packer from its entry on `bs` until it halts or reaches the rule list's entry. -/
def drive : Nat → Nat → TM2.Cfg palph PLbl St → Option (Nat × TM2.Cfg palph PLbl St)
  | 0, _, _ => none
  | fuel + 1, k, c =>
      if c.l = none ∨ c.l = some ruleEntry then some (k, c)
      else (TM2.step packProgram c).bind (drive fuel (k + 1))

/-- Where the packer stops on `bs`: the step count, the label (`none` when halted) and the
state. -/
def probe (bs : List Bool) : Option (Nat × Option PLbl × St) :=
  (drive 400 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p => (p.1, p.2.l, p.2.var)

/-- What the packer leaves at the handover: input, echo, declaration and letter records. -/
def handover (bs : List Bool) :
    Option (List Bool × List Bool × List WSym × List WSym) :=
  (drive 400 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p =>
    (p.2.stk (.inl .inp), p.2.stk (.inl .out), p.2.stk (.inr .decl), p.2.stk (.inr .letr))

/-! ## A whole query's bits

`Integrate.Examples.q1`: two declarations of different tags at the same index, one letter. -/

def b1 : List Bool := tokensBits (encQuery Integrate.Examples.q1)

example : b1.length = 78 := by decide

example : packCost Integrate.Examples.q1.states Integrate.Examples.q1.letters = 42 := by decide

/-- **The exact cost, at the continuation.** -/
example : probe b1 = some (42, some ruleEntry, .start) := by decide

/-- The declaration records, the letter records, the echo consumed, and the later fields' bits
unread. -/
example : handover b1 = some (tokensBits (tailToks Integrate.Examples.q1), [],
    stateStore Integrate.Examples.q1.states, letterStore Integrate.Examples.q1.letters) := by
  decide

/-- The records, spelled out: `l s ·`, `r s ·` and the letter `s ·`. -/
example : handover b1 = some (tokensBits (tailToks Integrate.Examples.q1), [],
    [.tok .l, .tok .s, .sep, .tok .r, .tok .s, .sep], [.tok .s, .sep]) := by decide

/-- The theorem, instantiated. -/
example : RunsTo packProgram 42 (pcfg .start packEntry b1 [] noCtr noRec)
    (pcfg .start ruleEntry (tokensBits (tailToks Integrate.Examples.q1)) [] noCtr
      (recs Integrate.Examples.q1.states Integrate.Examples.q1.letters)) :=
  pack_encQuery Integrate.Examples.q1

/-! ## Several records, multi-unit indexes, repeated and empty lists -/

/-- Three declarations, mixed tags, `inl 1` and `inr 1` both present; two letters, one of them
zero. The later fields are arbitrary: they are not read. -/
def q3 : Query where
  states := [Sum.inr 2, Sum.inl 1, Sum.inr 1]
  letters := [3, 0]
  rules := []
  edges := []
  final := []
  queryState := Sum.inl 0
  stack := []

def b3 : List Bool := tokensBits (encQuery q3)

example : probe b3 = some (packCost q3.states q3.letters, some ruleEntry, .start) := by decide

example : handover b3 = some (tokensBits (tailToks q3), [],
    [.tok .r, .tok .u, .tok .u, .tok .s, .sep, .tok .l, .tok .u, .tok .s, .sep,
      .tok .r, .tok .u, .tok .s, .sep],
    [.tok .u, .tok .u, .tok .u, .tok .s, .sep, .tok .s, .sep]) := by decide

/-- No declarations and no letters: empty record stores, and still the handover. -/
def q0 : Query := { q3 with states := [], letters := [] }

example : handover (tokensBits (encQuery q0)) = some (tokensBits (tailToks q0), [], [], []) := by
  decide

example : probe (tokensBits (encQuery q0)) = some (4 + 2 + (4 + 2), some ruleEntry, .start) := by
  decide

/-! ## Truncated, odd and malformed bits

`q1`'s declarations take 14 bits and its letters 6, so its first 20 bits are the tranche's
fields. -/

/-- Cut inside the declarations: rejected there, no record written. -/
example : probe (b1.take 9) = some (11, none, .reject) := by decide

example : (handover (b1.take 9)).map (fun h => (h.2.2.1, h.2.2.2)) = some ([], []) := by decide

/-- Cut inside the letters, at an odd length: the declarations are already written, the letters
are rejected. -/
example : probe (b1.take 17) = some (32, none, .reject) := by decide

example : (handover (b1.take 17)).map (fun h => h.2.2.1)
    = some (stateStore Integrate.Examples.q1.states) := by
  decide

/-- Cut exactly after the letters: both fields are complete, so the tranche hands over with no
bits left. Nothing later is claimed: the rule list's reader starts on empty input. -/
example : handover (b1.take 20) = some ([], [],
    stateStore Integrate.Examples.q1.states, letterStore Integrate.Examples.q1.letters) := by
  decide

/-- A declaration whose tag pair is `00` (a `u`, not `l` or `r`) is rejected by the tag kernel. -/
example : probe (tokensBits [.u, .s, .u, .s, .s]) = some (7, none, .reject) := by decide

/-- A letter list whose element is cut before its terminator. -/
example : probe (tokensBits [.s, .u, .s, .u]) = some (14, none, .reject) := by decide

/-- The rejection bound. -/
example : (11 : Nat) ≤ 3 * (b1.take 9).length + 3 ∧ 32 ≤ 3 * (b1.take 17).length + 3 := by
  decide

/-! ## Against #7936's frame

`Raw.Examples.qValid` passes `Checker.valid`, so `rawFrame` packs a frame; the machine's records
are that frame's declaration and letter regions. -/

def bV : List Bool := tokensBits (encQuery Raw.Examples.qValid)

example : (rawFrame bV Raw.Examples.trailer).map
      (fun f => f.take (stateStore Raw.Examples.qValid.states).length)
    = (handover bV).map fun h => h.2.2.1 := by decide

example : ∃ q : Query, rawQuery bV = some q ∧ valid q = true ∧
    RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bV [] noCtr noRec)
      (pcfg .start ruleEntry (tokensBits (tailToks q)) [] noCtr (recs q.states q.letters)) := by
  obtain ⟨q, hq, hv, hr, _⟩ :=
    pack_rawFrame (bs := bV) (trailer := Raw.Examples.trailer) (rawFrame_encQuery (by decide))
  exact ⟨q, hq, hv, hr⟩

/-! ## The rule region

A `Checker.valid` query with **two rules**, the first with **two targets** — one pushing the
two-letter replacement word `[0, 1]`, one pushing nothing — and the second pushing `[1]`. The
packer is driven from its entry to the **edge list's** entry. -/

def qR : Query where
  states := [Sum.inl 0, Sum.inl 1, Sum.inr 0]
  letters := [0, 1]
  rules := [⟨0, 0, [⟨1, [0, 1]⟩, ⟨0, []⟩]⟩, ⟨1, 1, [⟨0, [1]⟩]⟩]
  edges := [⟨Sum.inl 0, 0, [Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 0
  stack := [0]

example : valid qR = true := by decide

def bR : List Bool := tokensBits (encQuery qR)

/-- The edge list's entry: where the second tranche hands over. -/
def edgeEntry : PLbl := .q (.lst .edges .l1)

/-- Step until the machine halts or reaches the edge list's entry. -/
def drive3 : Nat → Nat → TM2.Cfg palph PLbl St → Option (Nat × TM2.Cfg palph PLbl St)
  | 0, _, _ => none
  | fuel + 1, k, c =>
      if c.l = none ∨ c.l = some edgeEntry then some (k, c)
      else (TM2.step packProgram c).bind (drive3 fuel (k + 1))

def probe3 (bs : List Bool) : Option (Nat × Option PLbl × St) :=
  (drive3 600 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p => (p.1, p.2.l, p.2.var)

/-- Input, echo, and the three record stacks at the stop. -/
def handover3 (bs : List Bool) :
    Option (List Bool × List Bool × List WSym × List WSym × List WSym) :=
  (drive3 600 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p =>
    (p.2.stk (.inl .inp), p.2.stk (.inl .out), p.2.stk (.inr .decl), p.2.stk (.inr .letr),
      p.2.stk (.inr .rule))

example : bR.length = 128 := by decide

/-- **The exact cost, at the edge list's entry.** -/
example : packCost qR.states qR.letters + ruleCost (qR.rules.map ruleTuple) = 169 := by decide

example : probe3 bR = some (169, some edgeEntry, .start) := by decide

/-- The declarations and letters preserved, the rule region written, the edges' bits unread. -/
example : handover3 bR = some (tokensBits (edgeTailToks qR), [], stateStore qR.states,
    letterStore qR.letters, ruleRegion qR.rules) := by decide

/-- The rule region, spelled out: count `2`; rule `0 ↦ 0` with **two** targets, `1` pushing
`[0, 1]` and `0` pushing nothing; rule `1 ↦ 1` with one target `0` pushing `[1]`. -/
example : ruleRegion qR.rules = ([.u, .u, .s,
    .s, .s, .u, .u, .s, .u, .s, .u, .u, .s, .s, .u, .s, .s, .s,
    .u, .s, .u, .s, .u, .s, .s, .u, .s, .u, .s] : List Tok).map WSym.tok := by decide

/-- The theorem, instantiated on the raw bits. -/
example : RunsTo packProgram 169 (pcfg .start packEntry bR [] noCtr noRec)
    (pcfg .start edgeEntry (tokensBits (edgeTailToks qR)) [] noCtr
      (recs3 qR.states qR.letters qR.rules)) :=
  pack3_encQuery qR

/-- **Against #7936's frame**: the rule region `rawFrame` packs is the one the machine wrote. -/
example : (rawFrame bR Raw.Examples.trailer).map (fun f =>
      (f.drop ((stateStore qR.states).length + 1
        + ((edgeStore qR.automaton.edges).length + 1))).take (ruleRegion qR.rules).length)
    = (handover3 bR).map fun h => h.2.2.2.2 := by decide

/-! ### Truncated and malformed rule lists

The declarations and letters take 34 bits and the rules 58, so bits 34–91 are the rule list. -/

/-- Cut inside the first rule's second target, at an even and at an odd length: rejected
there, with the declarations and letters already written and nothing on the rule stack. -/
example : probe3 (bR.take 60) = some (97, none, .reject) := by decide

example : probe3 (bR.take 61) = some (98, none, .reject) := by decide

example : (handover3 (bR.take 61)).map (fun h => (h.2.2.1, h.2.2.2.1, h.2.2.2.2))
    = some (stateStore qR.states, letterStore qR.letters, []) := by decide

/-- Cut inside the second rule's replacement word. -/
example : probe3 (bR.take 88) = some (133, none, .reject) := by decide

/-- Cut exactly after the rules: the region is written and the tranche hands over with no
bits left; nothing about the edges is claimed. -/
example : handover3 (bR.take 92) = some ([], [], stateStore qR.states, letterStore qR.letters,
    ruleRegion qR.rules) := by decide

/-- A tag pair `l` where a rule's source number belongs: the number kernel rejects. -/
example : probe3 (tokensBits (encListWith encState qR.states ++ encListWith encNat qR.letters
    ++ [.u, .s, .l, .s])) = some (74, none, .reject) := by decide

/-! ## The edge region

Three **distinct** edges, as raw bits: one with obligations `[inr 0, inl 1]` — **not** in
declaration order — one with **no** obligations, and one with the **duplicate** obligation list
`[inr 0, inr 0]`. The query is deliberately **not** `Checker.valid`: validation is a later phase,
and the packer writes the edges exactly as read, order and duplicates kept. -/

def qE : Query where
  states := [Sum.inl 0, Sum.inl 1, Sum.inr 0]
  letters := [0, 1]
  rules := [⟨0, 0, [⟨1, [0, 1]⟩, ⟨0, []⟩]⟩]
  edges := [⟨Sum.inl 0, 0, [Sum.inr 0, Sum.inl 1]⟩, ⟨Sum.inl 1, 1, []⟩,
    ⟨Sum.inr 0, 0, [Sum.inr 0, Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 0
  stack := [0]

example : valid qE = false := by decide

def bE : List Bool := tokensBits (encQuery qE)

/-- The final-state field's entry: where the third tranche hands over. -/
def finalEntry : PLbl := .q (.lst .final .l1)

/-- Step until the machine halts or reaches the final-state field's entry. -/
def drive4 : Nat → Nat → TM2.Cfg palph PLbl St → Option (Nat × TM2.Cfg palph PLbl St)
  | 0, _, _ => none
  | fuel + 1, k, c =>
      if c.l = none ∨ c.l = some finalEntry then some (k, c)
      else (TM2.step packProgram c).bind (drive4 fuel (k + 1))

def probe4 (bs : List Bool) : Option (Nat × Option PLbl × St) :=
  (drive4 1000 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p => (p.1, p.2.l, p.2.var)

/-- Input, echo, and the declaration and letter records at the stop. -/
def handover4 (bs : List Bool) : Option (List Bool × List Bool × List WSym × List WSym) :=
  (drive4 1000 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p =>
    (p.2.stk (.inl .inp), p.2.stk (.inl .out), p.2.stk (.inr .decl), p.2.stk (.inr .letr))

/-- The rule and edge regions, and the scratch and accumulator stacks, at the stop. -/
def records4 (bs : List Bool) : Option (List WSym × List WSym × List WSym × List WSym) :=
  (drive4 1000 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p =>
    (p.2.stk (.inr .rule), p.2.stk (.inr .edge), p.2.stk (.inr .tmp), p.2.stk (.inr .acc))

example : bE.length = 148 := by decide

example : packCost qE.states qE.letters + ruleCost (qE.rules.map ruleTuple)
    + edgesCost (qE.edges.map edgeTuple) = 301 := by decide

/-- **The exact cost, at the final-state field's entry.** -/
example : probe4 bE = some (301, some finalEntry, .start) := by decide

/-- The three earlier regions preserved, the edge records written, scratch and accumulator
empty again, the finals' bits unread. -/
example : handover4 bE = some (tokensBits (finalTailToks qE), [], stateStore qE.states,
    letterStore qE.letters) := by decide

example : records4 bE = some (ruleRegion qE.rules, edgeStore qE.edges, [], []) := by decide

/-- The edge records, spelled out: one separator per **whole** edge, the obligation lists
exactly as read — `r s · l u s` in that order, nothing for the empty one, and `r s · r s`
twice for the duplicate. -/
example : edgeStore qE.edges = [.tok .l, .tok .s, .tok .s, .tok .u, .tok .u, .tok .s, .tok .r,
    .tok .s, .tok .l, .tok .u, .tok .s, .sep,
    .tok .l, .tok .u, .tok .s, .tok .u, .tok .s, .tok .s, .sep,
    .tok .r, .tok .s, .tok .s, .tok .u, .tok .u, .tok .s, .tok .r, .tok .s, .tok .r, .tok .s,
    .sep] := by decide

/-- The theorem, instantiated on the raw bits. -/
example : RunsTo packProgram 301 (pcfg .start packEntry bE [] noCtr noRec)
    (pcfg .start finalEntry (tokensBits (finalTailToks qE)) [] noCtr
      (recs4 qE.states qE.letters qE.rules qE.edges)) :=
  pack4_encQuery qE

/-- **Against #7936's frame**, on a `Checker.valid` query with two edges, one with an empty
obligation list: the edge region `rawFrame` packs is the one the machine wrote. -/
def qV : Query := { qE with edges := [⟨Sum.inl 0, 0, [Sum.inr 0]⟩, ⟨Sum.inl 1, 1, []⟩] }

example : valid qV = true := by decide

example : (rawFrame (tokensBits (encQuery qV)) Raw.Examples.trailer).map (fun f =>
      (f.drop ((stateStore qV.states).length + 1)).take (edgeStore qV.edges).length)
    = (records4 (tokensBits (encQuery qV))).map fun h => h.2.1 := by decide

/-! ### Truncated and malformed edge lists

The declarations, letters and rules take 68 bits and the edges 62, so bits 68–129 are the
edge list. -/

/-- Cut inside the first edge's obligations, at an even and an odd length: rejected there,
with the three earlier regions written and no edge record. -/
example : probe4 (bE.take 76) = some (147, none, .reject) := by decide

example : probe4 (bE.take 77) = some (148, none, .reject) := by decide

example : (handover4 (bE.take 77)).map (fun h => (h.2.2.1, h.2.2.2))
    = some (stateStore qE.states, letterStore qE.letters) := by decide

example : (records4 (bE.take 77)).map (fun h => (h.1, h.2.1))
    = some (ruleRegion qE.rules, []) := by decide

/-- Cut inside the second edge, and inside the third. -/
example : probe4 (bE.take 90) = some (162, none, .reject) := by decide

example : probe4 (bE.take 105) = some (204, none, .reject) := by decide

/-- Cut exactly after the edges: the region is written and the tranche hands over with no bits
left; nothing about the finals is claimed. -/
example : (handover4 (bE.take 130)).map (fun h => h.1) = some [] := by decide

example : (records4 (bE.take 130)).map (fun h => h.2.1) = some (edgeStore qE.edges) := by
  decide

/-- A tag pair `l` inside the edge list's count: the count kernel rejects it at once. -/
example : probe4 (tokensBits (encListWith encState qE.states ++ encListWith encNat qE.letters
    ++ encListWith encRule qE.rules ++ [.u, .l])) = some (132, none, .reject) := by decide

/-- A count of one, then a `u` where the edge's source tag belongs. -/
example : probe4 (tokensBits (encListWith encState qE.states ++ encListWith encNat qE.letters
    ++ encListWith encRule qE.rules ++ [.u, .s, .u, .s])) = some (140, none, .reject) := by
  decide

/-! ## The whole syntax

A `Checker.valid` query with **two final states**, a queried state `inl 1`, and the
**three-letter** stack word `[1, 0, 1]`, as 140 raw bits, driven to syntax success. -/

def qF : Query where
  states := [Sum.inl 0, Sum.inl 1, Sum.inr 0]
  letters := [0, 1]
  rules := [⟨0, 0, [⟨1, [0, 1]⟩, ⟨0, []⟩]⟩]
  edges := [⟨Sum.inl 0, 0, [Sum.inr 0]⟩, ⟨Sum.inl 1, 1, []⟩]
  final := [Sum.inr 0, Sum.inl 1]
  queryState := Sum.inl 1
  stack := [1, 0, 1]

example : valid qF = true := by decide

def bF : List Bool := tokensBits (encQuery qF)

/-- Step until the machine halts or reaches syntax success. -/
def driveAll : Nat → Nat → TM2.Cfg palph PLbl St → Option (Nat × TM2.Cfg palph PLbl St)
  | 0, _, _ => none
  | fuel + 1, k, c =>
      if c.l = none ∨ c.l = some .ok then some (k, c)
      else (TM2.step packProgram c).bind (driveAll fuel (k + 1))

def probeAll (bs : List Bool) : Option (Nat × Option PLbl × St) :=
  (driveAll 1000 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p => (p.1, p.2.l, p.2.var)

/-- Whether every record stack at the stop holds exactly `R`, and what is left on the input
and the echo. -/
def regionsAll (bs : List Bool) (R : Dst → List WSym) : Option (Bool × List Bool × List Bool) :=
  (driveAll 1000 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p =>
    ([Dst.decl, .letr, .rule, .edge, .fin, .root, .word, .tmp, .acc].all fun d =>
      p.2.stk (.inr d) == R d, p.2.stk (.inl .inp), p.2.stk (.inl .out))

example : bF.length = 140 := by decide

example : fullCost qF = 293 := by decide

/-- **The exact cost, at syntax success.** -/
example : probeAll bF = some (293, some .ok, .start) := by decide

/-- Every region written — finals, queried state and stack word included — scratch and
accumulator empty, input exhausted. -/
example : regionsAll bF (recsAll qF) = some (true, [], []) := by decide

/-- The three new regions, spelled out. -/
example : recsAll qF .fin = [.tok .r, .tok .s, .sep, .tok .l, .tok .u, .tok .s, .sep] := by
  decide

example : recsAll qF .root = [.tok .l, .tok .u, .tok .s, .sep] := by decide

example : recsAll qF .word = ([.u, .u, .u, .s, .u, .s, .s, .u, .s] : List Tok).map WSym.tok := by
  decide

/-- The theorem, instantiated on the raw bits. -/
example : RunsTo packProgram 293 (pcfg .start packEntry bF [] noCtr noRec)
    (pcfg .start .ok [] [] noCtr (recsAll qF)) :=
  pack_full_run (rawQuery_encQuery qF)


/-- **#7936's frame is the regions the machine wrote**, in `queryFrame`'s layout. -/
example : rawFrame bF Raw.Examples.trailer = some (frameOf (recsAll qF) Raw.Examples.trailer) := by
  decide

/-- **Syntax is not validity**: `qE` above is syntactically complete but not `Checker.valid`;
the packer still reaches syntax success with its regions as read, while `rawFrame` refuses. -/
example : probeAll bE = some (fullCost qE, some .ok, .start) := by decide

example : regionsAll bE (recsAll qE) = some (true, [], []) := by decide

example : rawFrame bE Raw.Examples.trailer = none := by decide

/-! ### Truncated, missing and trailing fields

The declarations, letters, rules and edges take 100 bits, the finals 16, the queried state 6,
and the word 18. -/

/-- Cut inside the finals, at their very end (the queried state missing), inside the queried
state (odd), exactly after it (the word missing), and inside the word. -/
example : probeAll (bF.take 103) = some (223, none, .reject) := by decide

example : probeAll (bF.take 116) = some (251, none, .reject) := by decide

example : probeAll (bF.take 117) = some (252, none, .reject) := by decide

example : probeAll (bF.take 122) = some (261, none, .reject) := by decide

example : probeAll (bF.take 128) = some (267, none, .reject) := by decide

/-- One bit short (odd), and one token short. -/
example : probeAll bF.dropLast = some (281, none, .reject) := by decide

example : probeAll (bF.take 138) = some (280, none, .reject) := by decide

/-- **Trailing input** after a complete query: a whole token, a whole extra field, and an odd
bit — each read to the end, then rejected by the complete-input check. -/
example : probeAll (bF ++ [false, true]) = some (293, none, .reject) := by decide

example : probeAll (bF ++ tokensBits [.u, .s]) = some (293, none, .reject) := by decide

example : probeAll (bF ++ [false]) = some (293, none, .reject) := by decide

/-- The empty input. -/
example : probeAll [] = some (1, none, .reject) := by decide

/-- The rejection bound, on the longest of these. -/
example : 293 ≤ 4 * (bF ++ tokensBits [.u, .s]).length + 7 := by decide

/-! ## Physical assembly

The same raw bits driven past syntax success, through the normalization, to the handoff: the
frame stack, compared symbol for symbol with `Store.queryFrame` — nonempty edges, rules with
replacement words, finals and a three-letter stack word — and every other stack empty. `qF`
declares no state twice, so its normalized frame is its own. -/

/-- Step until the machine halts or reaches the handoff. -/
def driveHand : Nat → Nat → TM2.Cfg palph PLbl St → Option (Nat × TM2.Cfg palph PLbl St)
  | 0, _, _ => none
  | fuel + 1, k, c =>
      if c.l = none ∨ c.l = some .hand then some (k, c)
      else (TM2.step packProgram c).bind (driveHand fuel (k + 1))

/-- Where the machine stops, its frame stack, and whether every other stack is empty. -/
def atHand (bs : List Bool) : Option (Nat × Option PLbl × List WSym × Bool) :=
  (driveHand 2000 0 (pcfg .start packEntry bs [] noCtr noRec)).map fun p =>
    (p.1, p.2.l, p.2.stk (.inr .frame),
      [Dst.decl, .letr, .rule, .edge, .fin, .root, .word, .tmp, .acc, .nacc, .nscan, .ntgt,
        .nfwd, .nedge].all
        (fun d => p.2.stk (.inr d) == []) &&
      p.2.stk (.inl .inp) == [] && p.2.stk (.inl .out) == [])

example : assembleBound qF = 2112 := by decide

example : normStream qF = qF := by decide

/-- **The physical frame is `queryFrame`**, reached within the proved bound, with every other
stack empty. -/
example : atHand bF = some (549, some .hand,
    queryFrame qF.states qF.system qF.automaton qF.letters qF.queryState qF.stack [], true) := by
  decide

/-- The frame, spelled out: 76 symbols from 140 bits. -/
example : (queryFrame qF.states qF.system qF.automaton qF.letters qF.queryState qF.stack
    []).length = 76 := by decide

example : queryFrame qF.states qF.system qF.automaton qF.letters qF.queryState qF.stack [] =
    [.tok .l, .tok .s, .sep, .tok .l, .tok .u, .tok .s, .sep, .tok .r, .tok .s, .sep, .ssep,
      .tok .l, .tok .s, .tok .s, .tok .u, .tok .s, .tok .r, .tok .s, .sep,
      .tok .l, .tok .u, .tok .s, .tok .u, .tok .s, .tok .s, .sep, .ssep,
      .tok .u, .tok .s, .tok .s, .tok .s, .tok .u, .tok .u, .tok .s, .tok .u, .tok .s, .tok .u,
      .tok .u, .tok .s, .tok .s, .tok .u, .tok .s, .tok .s, .tok .s, .ssep,
      .tok .s, .sep, .tok .u, .tok .s, .sep, .ssep, .vmark,
      .tok .u, .tok .u, .tok .u, .tok .s, .tok .u, .tok .s, .tok .s, .tok .u, .tok .s, .ssep,
      .zmark, .tok .l, .tok .u, .tok .s, .sep, .ssep,
      .tok .r, .tok .s, .sep, .tok .l, .tok .u, .tok .s, .sep, .ssep] := by decide

/-- And it is the frame #7936's `rawFrame` packs. -/
example : rawFrame bF [] = (atHand bF).map fun h => h.2.2.1 := by decide

/-- The theorem, instantiated: the run and its bound. -/
example : ∃ j, j ≤ 2112 ∧ RunsTo packProgram j (pcfg .start packEntry bF [] noCtr noRec)
    (pcfg .start .hand [] [] noCtr (handE (queryFrame (normStream qF).states qF.system
      (normStream qF).automaton qF.letters qF.queryState qF.stack []))) := by
  obtain ⟨j, hj, r⟩ := pack_assemble (rawQuery_encQuery qF)
  have : assembleBound qF = 2112 := by decide
  exact ⟨j, by omega, r⟩

example : 2112 ≤ 50 * (bF.length + 1) ^ 3 ∧ 2 * 76 ≤ bF.length + 12 := by decide

/-- Syntax only: the invalid `qE` is assembled too — normalized as the machine normalizes, its
duplicate obligation list `[inr 0, inr 0]` becoming `[inr 0]` — while `rawFrame` refuses it. -/
example : (atHand bE).map (fun h => (h.2.1, h.2.2.1, h.2.2.2)) = some (some .hand,
    queryFrame (normStream qE).states qE.system (normStream qE).automaton qE.letters
      qE.queryState qE.stack [], true) := by
  decide

/-! ### Repeated declarations

A `Checker.valid` query declaring `inr 0` twice, with an edge whose canonical obligation list
repeats it with them. The machine deduplicates both on the machine, and the frame it hands over is
exactly `Normalize.normQuery`'s — not the original. -/

def qD2 : Query where
  states := [Sum.inr 0, Sum.inl 0, Sum.inr 0]
  letters := [0]
  rules := []
  edges := [⟨Sum.inl 0, 0, [Sum.inr 0, Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 0
  stack := [0]

example : Checker.valid qD2 = true := by decide

example : normStream qD2 = Normalize.normQuery qD2 := by decide

example : (Normalize.normQuery qD2).states = [Sum.inr 0, Sum.inl 0] ∧
    (Normalize.normQuery qD2).edges = [⟨Sum.inl 0, 0, [Sum.inr 0]⟩] := by decide

example : atHand (tokensBits (encQuery qD2)) = some (323, some .hand,
    queryFrame (Normalize.normQuery qD2).states qD2.system (Normalize.normQuery qD2).automaton
      qD2.letters qD2.queryState qD2.stack [], true) := by
  decide

example : (atHand (tokensBits (encQuery qD2))).map (fun h => h.2.2.1)
    ≠ some (queryFrame qD2.states qD2.system qD2.automaton qD2.letters qD2.queryState qD2.stack
      []) := by
  decide

/-- Rejection is unaffected: trailing and truncated inputs still halt in `reject` before any
assembly. -/
example : (atHand (bF ++ [false, true])).map (fun h => (h.1, h.2.1)) = some (293, none) := by
  decide

example : (atHand (bF.take 128)).map (fun h => (h.1, h.2.1, h.2.2.1))
    = some (267, none, []) := by decide

end Silmaril.Computability.Pds.Pack.Examples

end
