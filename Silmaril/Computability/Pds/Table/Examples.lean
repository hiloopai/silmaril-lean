module

public import Silmaril.Computability.Pds.Table.Thms

/-!
# The repeated check, run

The kernel runs the machine on real `Encode.encQuery` encodings: one whose **every** rule has
a declared source state, one whose **second** rule does not, and one whose **first** rule does
not. The two rejections happen in different rounds, and the round boundaries are visible —
each round starts with the whole encoding back on the input stack and the index advanced.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace Silmaril.Computability.Pds.Table.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Turing

/-- A complete query whose two rules both have a declared source state. -/
def q1 : Query where
  states := [Sum.inl 1, Sum.inl 2, Sum.inr 0]
  letters := [0]
  rules := [⟨1, 0, [⟨1, [0]⟩]⟩, ⟨2, 0, []⟩]
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := [0]

/-- The same query, with the **second** rule's source never declared. -/
def q2 : Query := { q1 with rules := [⟨1, 0, [⟨1, [0]⟩]⟩, ⟨7, 0, []⟩] }

/-- And with the **first** rule's source never declared. -/
def q3 : Query := { q1 with rules := [⟨7, 0, [⟨1, [0]⟩]⟩, ⟨2, 0, []⟩] }

/-- Their encodings, as bits. -/
def b1 : List Bool := tokensBits (encQuery q1)

/-- The second query's encoding. -/
def b2 : List Bool := tokensBits (encQuery q2)

/-- The third query's encoding. -/
def b3 : List Bool := tokensBits (encQuery q3)

/-- The machine's initial configuration on a bit string. -/
def start (bs : List Bool) : TM2.Cfg alph QLbl St :=
  cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr

/-- What we observe after `k` transitions: whether the machine has halted, its state, what is
left on the input stack, and whether the output stack is the whole encoding reversed. -/
def obs (bs : List Bool) (k : Nat) : Option (Bool × St × List Bool × Bool) :=
  (runSteps tabProgram k (start bs)).map fun c =>
    (c.l.isNone, c.var, c.stk Stk.inp, c.stk Stk.out == bs.reverse)

/-- The round index, the skip countdown and the input stack's height at a given step. -/
def roundState (bs : List Bool) (k : Nat) : Option (Option QLbl × Nat × Nat × Nat) :=
  (runSteps tabProgram k (start bs)).map fun c =>
    (c.l, (c.stk (Stk.ctr .idx)).length, (c.stk (Stk.ctr .skip)).length,
      (c.stk Stk.inp).length)

/-- The flag, the key and the round index at a given step. -/
def verdictState (bs : List Bool) (k : Nat) : Option (Option QLbl × Nat × Nat × Nat) :=
  (runSteps tabProgram k (start bs)).map fun c =>
    (c.l, (c.stk (Stk.ctr .flag)).length, (c.stk (Stk.ctr .key)).length,
      (c.stk (Stk.ctr .idx)).length)

/-! ## Fully scoped

A hundred and eight bits of `Encode.encQuery`: decoded, and then **one round per rule**. -/

example : b1.length = 108 := by decide

example : decQuery (encQuery q1) = some q1 := by decide

example : q1.wellFormed = true := by decide

example : Checker.valid q1 = true := by decide

example : tabLang b1 = true := by decide

/-- The machine accepts in exactly 1378 transitions, with the input exhausted and the **whole
encoding intact** on the output stack, reversed. -/
example : obs b1 1378 = some (true, St.accept, [], true) := by decide

/-- And a 1379th transition is unavailable. -/
example : runSteps tabProgram 1379 (start b1) = none := by decide

/-- Comfortably inside the proved cubic bound. -/
example : tabBound b1.length = 13964060 := by decide

/-! ## The rounds are visible

Each round begins at the traversal's entry label with the **whole encoding back on the input
stack**, the output stack empty, and the index and the skip countdown equal: round 0 at step
242, round 1 at 739, and the round that finds nothing left to check at 1252. -/

example : roundState b1 242
    = some (some (QLbl.lst ListSite.rstates LPos.l1), 0, 0, 108) := by decide

example : roundState b1 739
    = some (some (QLbl.lst ListSite.rstates LPos.l1), 1, 1, 108) := by decide

example : roundState b1 1252
    = some (some (QLbl.lst ListSite.rstates LPos.l1), 2, 2, 108) := by decide

/-- At each round's verdict the key is the rule's source — `1`, then `2` — the flag holds the
match the scan found, and the round index is preserved **across the scan**. -/
example : verdictState b1 621 = some (some (QLbl.val VPos.rvd), 1, 1, 0) := by decide

example : verdictState b1 1131 = some (some (QLbl.val VPos.rvd), 1, 2, 1) := by decide

/-! ## Scope-invalid in the second round

`q2` decodes perfectly — `decQuery` returns it — but its second rule's source `7` was never
declared, so `Query.wellFormed` and the checker's `valid` reject it, and the machine runs the
first round to a match and the second to **no** match. -/

example : decQuery (encQuery q2) = some q2 := by decide

example : q2.wellFormed = false := by decide

example : Checker.valid q2 = false := by decide

example : tabLang b2 = false := by decide

/-- The first round finds its key; the second does not, and the machine rejects there. -/
example : verdictState b2 671 = some (some (QLbl.val VPos.rvd), 1, 1, 0) := by decide

example : verdictState b2 1263 = some (some (QLbl.val VPos.rvd), 0, 7, 1) := by decide

example : obs b2 1264 = some (true, St.reject, [], true) := by decide

/-! ## Scope-invalid in the first round

With the **first** rule out of scope the machine rejects in round 0 — at step 732, less than
the 1264 the second-round failure costs. The rounds are where the work is. -/

example : decQuery (encQuery q3) = some q3 := by decide

example : q3.wellFormed = false := by decide

example : tabLang b3 = false := by decide

example : obs b3 732 = some (true, St.reject, [], true) := by decide

/-! ## Syntax is still rejected in full

A truncated encoding fails **inside a field**, long before any round — here the fifty-bit
prefix is consumed and the field it was in runs out of input; trailing bits are read and
rejected **at the finish**, which is `decQuery`'s own completeness requirement; the empty
string fails at once. -/

example : tabLang (b1.take 50) = false := by decide

example : obs (b1.take 50) 59 = some (true, St.reject, [], true) := by decide

example : tabLang (b1 ++ [false, true]) = false := by decide

example : ((runSteps tabProgram 131 (start (b1 ++ [false, true]))).map fun c =>
    (c.l.isNone, c.var)) = some (true, St.reject) := by decide

example : tabLang ([] : List Bool) = false := by decide

example : ((runSteps tabProgram 1 (start ([] : List Bool))).map fun c =>
    (c.l.isNone, c.var)) = some (true, St.reject) := by decide

/-! ## What is not checked

The machine decides **one** conjunct. `q4` has a rule whose popped symbol is not a declared
letter and an edge whose source state was never declared: its rules' sources are all declared,
so this machine accepts its encoding, while `Query.wellFormed` and `Checker.valid` reject
it. -/

/-- Every rule source declared, but the popped symbol and the edge source are not. -/
def q4 : Query where
  states := [Sum.inl 1]
  letters := [0]
  rules := [⟨1, 5, []⟩]
  edges := [⟨Sum.inr 9, 0, []⟩]
  final := []
  queryState := Sum.inl 1
  stack := []

/-- Its encoding. -/
def b4 : List Bool := tokensBits (encQuery q4)

example : decQuery (encQuery q4) = some q4 := by decide

example : rulesScoped q4 = true := by decide

example : q4.wellFormed = false := by decide

example : Checker.valid q4 = false := by decide

example : tabLang b4 = true := by decide

end Silmaril.Computability.Pds.Table.Examples
