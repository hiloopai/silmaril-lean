module

public import Silmaril.Computability.Pds.Clause.Thms

/-!
# The clause, run

The kernel runs the machine on real `Encode.encQuery` encodings: queries that satisfy every
condition the machine checks, and others that fail exactly one each — a rule's source, popped
symbol or target location, an edge's source or letter, an obligation's scope or tag, and the
three ways an obligation list can fail to be **canonical**: the right states in the wrong
order, one occurrence too few, and one too many.

Two of the membership failures are *tagged* mismatches, which is what the serialized-state key
buys: an obligation `inr 1` is **not** the declared state `inl 1` even though they share an
index, and an obligation `inl 1` *is* declared but is a control **root**, which
`Checker.edgeNoRoot` forbids.

The canonicality failures are what the earlier passes could not see: every obligation of `q8`
is declared and auxiliary, and `q8` is still rejected, because `Saturation.canon` fixes the
obligations' **order**; and `q9`'s list is in scope, in order and duplicate-free, and is still
rejected, because the declared states repeat and a canonical list repeats with them — while
`q10`'s duplicated list is accepted for exactly that reason.

The last two conditions are the **final states**' scope and the **queried root**: `q19` is
declared and is not a control root, `q20` is a control root that was never declared, and
`q12`'s queried state — the one case the earlier slices accepted and `Checker.valid` rejects —
is now rejected too. In every example here the machine's verdict **is** `Checker.valid`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

@[expose] public section

namespace Silmaril.Computability.Pds.Clause.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Turing

/-- A complete query satisfying every condition the machine checks. -/
def q1 : Query where
  states := [Sum.inl 1, Sum.inl 2, Sum.inr 0]
  letters := [0, 1]
  rules := [⟨1, 0, [⟨2, [1]⟩]⟩, ⟨2, 1, []⟩]
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := [0]

/-- An **edge source** that was never declared. -/
def q2 : Query := { q1 with edges := [⟨Sum.inl 5, 0, [Sum.inr 0]⟩] }

/-- An **edge letter** outside the alphabet. -/
def q3 : Query := { q1 with edges := [⟨Sum.inl 1, 7, [Sum.inr 0]⟩] }

/-- An **obligation that is a control root** — declared, but `Checker.edgeNoRoot` forbids it.
A tagged mismatch the index alone cannot see. -/
def q4 : Query := { q1 with edges := [⟨Sum.inl 1, 0, [Sum.inl 1]⟩] }

/-- An **obligation with a declared index but the other tag**: `inr 1` is not `inl 1`. -/
def q5 : Query := { q1 with edges := [⟨Sum.inl 1, 0, [Sum.inr 1]⟩] }

/-- A **rule source** that was never declared. -/
def q6 : Query := { q1 with rules := [⟨7, 0, [⟨2, [1]⟩]⟩, ⟨2, 1, []⟩] }

/-! ## The canonicality examples

Two declared auxiliary states and one edge, so the lockstep walk has something to do. -/

/-- A valid query whose obligation list **is** `Saturation.canon`'s fixed point. -/
def q7 : Query where
  states := [Sum.inl 1, Sum.inr 0, Sum.inr 1]
  letters := [0]
  rules := []
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0, Sum.inr 1]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := []

/-- **The same set, in the wrong order.** Every obligation is declared and auxiliary, so the
membership sweeps pass it; `canon` orders the list by the declarations, so this one fails. -/
def q8 : Query where
  states := [Sum.inl 1, Sum.inr 0, Sum.inr 1]
  letters := [0]
  rules := []
  edges := [⟨Sum.inl 1, 0, [Sum.inr 1, Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := []

/-- **A multiplicity mismatch.** The declared states repeat, so the canonical list repeats too
— and a list that is in scope, in order and duplicate-free is one occurrence short. -/
def q9 : Query where
  states := [Sum.inl 1, Sum.inr 0, Sum.inr 0]
  letters := [0]
  rules := []
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := []

/-- **Canonical repetition**, accepted: the obligation list repeats exactly as the declarations
do. This is `Thms.canon_dup`'s situation, and the machine gets it right. -/
def q10 : Query where
  states := [Sum.inl 1, Sum.inr 0, Sum.inr 0]
  letters := [0]
  rules := []
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0, Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := []

/-- **One occurrence too many**: the cursor runs past the declarations. -/
def q11 : Query where
  states := [Sum.inl 1, Sum.inr 0, Sum.inr 0]
  letters := [0]
  rules := []
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := []

/-- **A query with no edges at all**: the pass has nothing to check and leaves at once. -/
def q12 : Query where
  states := []
  letters := []
  rules := []
  edges := []
  final := []
  queryState := Sum.inl 0
  stack := []

/-- The bits of a query's encoding. -/
def bitsOf (q : Query) : List Bool := tokensBits (encQuery q)

/-- The machine's initial configuration on a bit string. -/
def start (bs : List Bool) : TM2.Cfg alph QLbl St :=
  cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr

/-- What we observe after `k` transitions: whether the machine has halted, its state, and
whether the encoding is intact on the input stack with the output stack empty. -/
def obs (bs : List Bool) (k : Nat) : Option (Bool × St × Bool × Bool) :=
  (runSteps clProgram k (start bs)).map fun c =>
    (c.l.isNone, c.var, c.stk Stk.inp == bs, c.stk Stk.out == [])

/-! ## Every condition holds

A hundred and twenty bits of `Encode.encQuery`, decoded and then checked by **ten passes**. -/

example : (bitsOf q1).length = 120 := by decide

example : decQuery (encQuery q1) = some q1 := by decide

example : Checker.valid q1 = true := by decide

example : rulesClause q1 = true := by decide

example : edgeClause q1 = true := by decide

example : canonClause q1 = true := by decide

example : finalClause q1 = true := by decide

example : rootClause q1 = true := by decide

example : clLang (bitsOf q1) = true := by decide

/-- The machine accepts in exactly 11133 transitions, with the **encoding intact** on the input
stack and the output stack empty — the configuration a further clause's first pass expects. -/
example : obs (bitsOf q1) 11133 = some (true, St.accept, true, true) := by decide

/-! ## One failure per pass

The conditions are decided in order — rule sources, rule pops, rule targets, edge sources,
edge letters, obligations, canonicality — so where a query fails is visible in the step
count. -/

example : clLang (bitsOf q6) = false := by decide

example : obs (bitsOf q6) 792 = some (true, St.reject, false, false) := by decide

example : clLang (bitsOf q2) = false := by decide

example : obs (bitsOf q2) 4496 = some (true, St.reject, false, false) := by decide

example : clLang (bitsOf q3) = false := by decide

example : obs (bitsOf q3) 5575 = some (true, St.reject, false, false) := by decide

/-! ## Tagged mismatches

Both of these fail in the sixth pass, and only because the key carries its tag. -/

example : clLang (bitsOf q4) = false := by decide

example : obs (bitsOf q4) 5925 = some (true, St.reject, false, false) := by decide

example : clLang (bitsOf q5) = false := by decide

example : obs (bitsOf q5) 5931 = some (true, St.reject, false, false) := by decide

/-- `q4`'s obligation `inl 1` **is** a declared state — the membership scan finds it — and the
round still rejects, on the key's tag. -/
example : (Sum.inl 1 : Nat ⊕ Nat) ∈ q4.states := by decide

/-- And `q4` passes `Encode.Query.wellFormed`, which has no auxiliary-state condition, while
`Checker.valid` and this machine reject it. -/
example : q4.wellFormed = true := by decide

example : Checker.valid q4 = false := by decide

/-- `q5`'s obligation `inr 1` shares its index with the declared `inl 1` and is **not** it. -/
example : (Sum.inr 1 : Nat ⊕ Nat) ∉ q5.states := by decide

example : Checker.valid q5 = false := by decide

/-! ## Canonicality

The seventh pass. The lockstep walk reads the declared states one at a time against the
checked edge's obligation list and a cursor into it. -/

example : (bitsOf q7).length = 76 := by decide

example : Checker.valid q7 = true := by decide

example : canonClause q7 = true := by decide

example : clLang (bitsOf q7) = true := by decide

/-- The walk is what the pass runs, and it is the conjunct. -/
example : cwalk [Sum.inr 0, Sum.inr 1] q7.states 0 = true := by decide

example : obs (bitsOf q7) 6118 = some (true, St.accept, true, true) := by decide

/-! ### The same set, in the wrong order

Every obligation is declared and auxiliary — the membership passes accept it — and the
canonical list is the other order, so the compare at the cursor fails. -/

example : q8.edges.all (fun e => e.targets.all fun x => decide (x ∈ q8.states) && x.isRight)
    = true := by decide

example : edgeClause q8 = true := by decide

example : Saturation.canon q8.states [Sum.inr 1, Sum.inr 0] = [Sum.inr 0, Sum.inr 1] := by
  decide

example : canonClause q8 = false := by decide

example : clLang (bitsOf q8) = false := by decide

/-- The cursor's obligation is not the declared state the walk is at, so the compare's flag
comes back empty and the round rejects. -/
example : obs (bitsOf q8) 3474 = some (true, St.reject, false, false) := by decide

/-! ### A multiplicity mismatch

`q9`'s obligation list is in scope, in the declared order **and** duplicate-free. It is still
not canonical: the declared states repeat, so the canonical list has `inr 0` twice. A
sorted-plus-`Nodup` check would accept it; the walk does not. -/

example : edgeClause q9 = true := by decide

example : ([Sum.inr 0] : List (Nat ⊕ Nat)).Nodup := by decide

example : Saturation.canon q9.states [Sum.inr 0] = [Sum.inr 0, Sum.inr 0] := by decide

example : canonClause q9 = false := by decide

example : clLang (bitsOf q9) = false := by decide

/-- The cursor runs out of obligations while a declared state still demands one, so the round
rejects at the compare traversal's own reject label. -/
example : obs (bitsOf q9) 3159 = some (true, St.start, false, false) := by decide

/-! ### Canonical repetition, accepted

The same declarations, with the obligation list repeating as they do. -/

example : Saturation.canon q10.states [Sum.inr 0, Sum.inr 0] = [Sum.inr 0, Sum.inr 0] := by
  decide

example : Checker.valid q10 = true := by decide

example : canonClause q10 = true := by decide

example : clLang (bitsOf q10) = true := by decide

example : obs (bitsOf q10) 5835 = some (true, St.accept, true, true) := by decide

/-! ### One occurrence too many

The cursor has not run out, but it never comes out even with the list. -/

example : canonClause q11 = false := by decide

example : clLang (bitsOf q11) = false := by decide

example : obs (bitsOf q11) 4915 = some (true, St.start, false, false) := by decide

/-! ### No edges at all

Nothing for the edge passes to check, and the walk that would locate the first edge runs off
the end of the list — which is where the handover sits. `q12` is still **rejected**, by the
last pass: its queried state is not declared. -/

example : (bitsOf q12).length = 16 := by decide

example : canonClause q12 = true := by decide

example : nodupClause q12 = true := by decide

example : rootClause q12 = false := by decide

example : Checker.valid q12 = false := by decide

example : clLang (bitsOf q12) = false := by decide

example : obs (bitsOf q12) 497 = some (true, St.reject, false, false) := by decide

/-! ## Deduplication

The eighth pass. Two declared states and two letters, so a pair of edges can agree on its
source and letter and still differ — which is the case the pass has to get right. -/

/-- The base the deduplication examples share: nothing but the states and letters a pair of
edges needs. -/
def dbase : Query where
  states := [Sum.inl 1, Sum.inr 0]
  letters := [0, 1]
  rules := []
  edges := []
  final := []
  queryState := Sum.inl 1
  stack := []

/-- The leanest base a pair of edges needs: one declared state and one letter. -/
def mbase : Query where
  states := [Sum.inr 0]
  letters := [0]
  rules := []
  edges := []
  final := []
  queryState := Sum.inl 0
  stack := []

/-- An edge, and the same edge again. -/
def q13 : Query :=
  { mbase with edges := [⟨Sum.inr 0, 0, [Sum.inr 0]⟩, ⟨Sum.inr 0, 0, [Sum.inr 0]⟩] }

/-- **The same source and the same letter, different obligations**: distinct edges, and the
pass must say so — which is what the declared-state rounds are for. -/
def q14 : Query :=
  { dbase with edges := [⟨Sum.inl 1, 0, [Sum.inr 0]⟩, ⟨Sum.inl 1, 0, []⟩] }

/-- **A duplicate that is not adjacent**: positions 0 and 2, with a different edge between
them. -/
def q15 : Query :=
  { mbase with edges := [⟨Sum.inr 0, 0, [Sum.inr 0]⟩, ⟨Sum.inr 0, 0, []⟩,
      ⟨Sum.inr 0, 0, [Sum.inr 0]⟩] }

/-- **Empty obligation lists**, told apart by their letters. -/
def q16 : Query := { dbase with edges := [⟨Sum.inl 1, 0, []⟩, ⟨Sum.inl 1, 1, []⟩] }

/-- Told apart by their **sources** — one a control root, one auxiliary. -/
def q17 : Query :=
  { dbase with edges := [⟨Sum.inl 1, 0, [Sum.inr 0]⟩, ⟨Sum.inr 0, 0, [Sum.inr 0]⟩] }

/-! ### A duplicate edge -/

example : (bitsOf q13).length = 58 := by decide

example : q13.edges.Nodup = False := by decide

example : canonClause q13 = true := by decide

example : nodupClause q13 = false := by decide

example : clLang (bitsOf q13) = false := by decide

/-- The pair agrees on its source, its letter and every declared state, so the pass rejects
where the declared states run out. -/
example : obs (bitsOf q13) 4972 = some (true, St.start, false, false) := by decide

/-! ### The same source and letter, different obligations

Every earlier pass accepts this query, and so does this one: the edges are distinct. -/

example : (bitsOf q14).length = 72 := by decide

example : q14.edges.Nodup := by decide

example : nodupClause q14 = true := by decide

example : validEdgesRules q14 = true := by decide

example : obs (bitsOf q14) 8221 = some (true, St.accept, true, true) := by decide

/-! ### A duplicate that is not adjacent

The pass compares **every** pair, so positions 0 and 2 are compared after 0 and 1. -/

example : (bitsOf q15).length = 68 := by decide

example : q15.edges.Nodup = False := by decide

example : nodupClause q15 = false := by decide

example : clLang (bitsOf q15) = false := by decide

example : obs (bitsOf q15) 8127 = some (true, St.start, false, false) := by decide

/-! ### Empty obligation lists -/

example : (bitsOf q16).length = 68 := by decide

example : nodupClause q16 = true := by decide

example : clLang (bitsOf q16) = true := by decide

example : obs (bitsOf q16) 6320 = some (true, St.accept, true, true) := by decide

/-! ### Different sources

One source a control root, the other auxiliary: the source test's own tagged comparison. -/

example : (bitsOf q17).length = 76 := by decide

example : nodupClause q17 = true := by decide

example : clLang (bitsOf q17) = true := by decide

/-! ## The final states and the queried root

The last two passes. Both are the generic sweep against the declared states; the root's verdict
also tests that the key's tag is **empty**, which is `Sum.isLeft`. -/

/-- **No edges, no final states, and a declared control root**: valid, and the shortest
accepted encoding here. -/
def q18 : Query where
  states := [Sum.inl 0]
  letters := []
  rules := []
  edges := []
  final := []
  queryState := Sum.inl 0
  stack := []

/-- A **declared** queried state that is not a control root. -/
def q19 : Query := { q18 with states := [Sum.inl 0, Sum.inr 0], queryState := Sum.inr 0 }

/-- A control **root** that was never declared. -/
def q20 : Query := { q18 with queryState := Sum.inl 5 }

/-- A **final state** that was never declared. -/
def q21 : Query := { q18 with final := [Sum.inr 3] }

/-- A declared final state, and a second one that is not. -/
def q22 : Query :=
  { q18 with states := [Sum.inl 0, Sum.inr 0], final := [Sum.inr 0, Sum.inl 7] }

/-! ### The empty final list, accepted -/

example : (bitsOf q18).length = 22 := by decide

example : q18.final = [] := by decide

example : finalClause q18 = true := by decide

example : rootClause q18 = true := by decide

example : Checker.valid q18 = true := by decide

example : clLang (bitsOf q18) = true := by decide

example : obs (bitsOf q18) 760 = some (true, St.accept, true, true) := by decide

/-! ### A declared root with the wrong tag

`q19`'s queried state **is** declared — the membership scan finds it — and the pass still
rejects, on the key's tag. -/

example : (Sum.inr 0 : Nat ⊕ Nat) ∈ q19.states := by decide

example : q19.queryState.isLeft = false := by decide

example : rootClause q19 = false := by decide

example : Checker.valid q19 = false := by decide

example : clLang (bitsOf q19) = false := by decide

example : obs (bitsOf q19) 851 = some (true, St.reject, false, false) := by decide

/-! ### A control root that was never declared -/

example : q20.queryState.isLeft = true := by decide

example : (Sum.inl 5 : Nat ⊕ Nat) ∉ q20.states := by decide

example : rootClause q20 = false := by decide

example : clLang (bitsOf q20) = false := by decide

example : obs (bitsOf q20) 934 = some (true, St.reject, false, false) := by decide

/-! ### A final state outside the declarations

The ninth pass rejects before the tenth runs, and it rejects at whichever final state fails —
`q22`'s second one. -/

example : finalClause q21 = false := by decide

example : clLang (bitsOf q21) = false := by decide

example : obs (bitsOf q21) 905 = some (true, St.reject, false, false) := by decide

example : finalClause q22 = false := by decide

example : clLang (bitsOf q22) = false := by decide

example : obs (bitsOf q22) 1688 = some (true, St.reject, false, false) := by decide

/-! ## What the machine decides, in the checker's own terms

**`Checker.valid`, exactly** — all six conjuncts (`Thms.clLang_valid`,
`Thms.clLang_tokensBits_valid`). Nothing beyond `Checker.valid` is claimed: the reachability
checker is not decided here. -/

example : validEdgesRules q1 = true := by decide

example : Checker.valid q1 = true := by decide

example : clLang (bitsOf q1) = true := by decide

example : Checker.valid q12 = false := by decide

example : validEdgesRules q12 = true := by decide

example : clLang (bitsOf q12) = false := by decide

/-! ## Syntax is still rejected in full -/

example : clLang ((bitsOf q1).take 40) = false := by decide

example : ((runSteps clProgram 48 (start ((bitsOf q1).take 40))).map fun c =>
    (c.l.isNone, c.var)) = some (true, St.reject) := by decide

example : clLang (bitsOf q1 ++ [false, true]) = false := by decide

example : ((runSteps clProgram 144 (start (bitsOf q1 ++ [false, true]))).map fun c =>
    (c.l.isNone, c.var)) = some (true, St.reject) := by decide

example : clLang ([] : List Bool) = false := by decide

/-! ## The bound

Uniform and explicit, and very loose: the actual accepting run on `q1` is 11133
transitions. -/

example : cnRound 120 = 275674 := by decide

example : ddRound 120 = 395848 := by decide

example : clSweep 120 = 465072938 := by decide

example : clBound 120 = 768576979606 := by decide

end Silmaril.Computability.Pds.Clause.Examples
