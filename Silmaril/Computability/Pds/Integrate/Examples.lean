module

public import Silmaril.Computability.Pds.Integrate.Thms

/-!
# The integrated machine, run

The kernel executes the single machine on real `Encode.encQuery` encodings: one whose queried
state is declared, one whose queried state is **not** — syntactically perfect, and even
`Query.wellFormed`, but out of scope — and on truncated and trailing input. The three
rejections happen at three different places.
-/

set_option maxRecDepth 20000

@[expose] public section

namespace Silmaril.Computability.Pds.Integrate.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Integrate
open Turing

/-- A complete query whose queried state is one of the declared states. -/
def q1 : Query where
  states := [Sum.inl 0, Sum.inr 0]
  letters := [0]
  rules := [⟨0, 0, [⟨1, [0]⟩]⟩]
  edges := [⟨Sum.inl 0, 0, [Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 0
  stack := [0]

/-- The same query with a queried state that was never declared. -/
def q2 : Query := { q1 with queryState := Sum.inr 5 }

/-- Their encodings, as bits. -/
def b1 : List Bool := tokensBits (encQuery q1)

/-- The scope-invalid one's encoding. -/
def b2 : List Bool := tokensBits (encQuery q2)

/-- Run the machine to its halt, reporting the step count and the state. -/
def probe (bs : List Bool) : Option (Nat × St) :=
  (List.range 900).findSome? fun k =>
    match runSteps intProgram k
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr) with
    | none => none
    | some c => if c.l = none then some (k, c.var) else none

/-! ## Fully scoped

Seventy-eight bits of `Encode.encQuery`, decoded and root-scope-checked by **one** machine in
281 transitions. -/

example : b1.length = 78 := by decide

example : decQuery (encQuery q1) = some q1 := by decide

example : intLang b1 = true := by decide

example : probe b1 = some (281, St.accept) := by decide

/-- **The handover format**: the input is exhausted and the whole encoding is back on the
output stack, reversed — so one more restore replays it for the next conjunct. -/
example : ((runSteps intProgram 281
    (cfg .start (QLbl.lst ListSite.states LPos.l1) b1 [] noCtr)).map fun c =>
      (c.stk Stk.inp, c.stk Stk.out == b1.reverse)) = some ([], true) := by decide

/-- The key stacks held the queried state throughout; the verdict consumed the one match. -/
example : ((runSteps intProgram 281
    (cfg .start (QLbl.lst ListSite.states LPos.l1) b1 [] noCtr)).map fun c =>
      ((c.stk (Stk.ctr .key)).length, (c.stk (Stk.ctr .keyTag)).length,
        (c.stk (Stk.ctr .flag)).length)) = some (0, 0, 0) := by decide

/-- Comfortably inside the proved quadratic bound. -/
example : intBound b1.length = 68880 := by decide

/-! ## Syntactically accepted, scope-invalid

`q2` decodes perfectly — `decQuery` returns it, and it even passes the checker's
`Query.wellFormed` — but its queried state `inr 5` is not among the declared states. The
machine runs **both** traversals and rejects at the verdict. -/

example : decQuery (encQuery q2) = some q2 := by decide

example : q2.wellFormed = true := by decide

example : ((specQuery b2).map fun p => ((toQuery p.1).queryState, (toQuery p.1).states))
    = some (Sum.inr 5, [Sum.inl 0, Sum.inr 0]) := by decide

example : intLang b2 = false := by decide

example : probe b2 = some (343, St.reject) := by decide

/-! ## Malformed and trailing input

A truncated encoding fails **inside a field**, long before the scan; trailing bits are read
and rejected **at the finish**, which is `decQuery`'s own completeness requirement. -/

example : intLang (b1.take 70) = false := by decide

example : probe (b1.take 70) = some (88, St.reject) := by decide

example : intLang (b1 ++ [false, true]) = false := by decide

example : probe (b1 ++ [false, true]) = some (98, St.reject) := by decide

example : intLang ([] : List Bool) = false := by decide

/-! ## The decoder's own run is unchanged

The teeing only pushes onto the key stacks: the first 98 transitions are the decoder's, and
the output stack at that point is the whole encoding reversed — exactly what
`Grammar.queryReader_output` gives for the untouched machine. -/

example : ((runSteps intProgram 98
    (cfg .start (QLbl.lst ListSite.states LPos.l1) b1 [] noCtr)).map fun c =>
      (c.l, c.stk Stk.inp, c.stk Stk.out == b1.reverse))
    = some (some (QLbl.val VPos.rst), [], true) := by decide

example : ((runSteps intProgram 98
    (cfg .start (QLbl.lst ListSite.states LPos.l1) b2 [] noCtr)).map fun c =>
      ((c.stk (Stk.ctr .key)).length, (c.stk (Stk.ctr .keyTag)).length))
    = some (5, 1) := by decide

end Silmaril.Computability.Pds.Integrate.Examples
