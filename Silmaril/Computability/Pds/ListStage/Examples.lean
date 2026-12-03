module

public import Silmaril.Computability.Pds.ListStage.Thms

/-!
# The list-field machine, run

The kernel executes the machine on a well-formed field, on a zero-length field, on a
truncated length prefix, on a malformed element and on a field with a trailing suffix. The
label-lifting construction is exercised by embedding the whole program in a machine with an
extra label and running it there.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.ListStage.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.ListStage
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## A two-element field

The bits of `[1, 0]`: a length prefix of two, then the unary numbers one and zero. Twelve
bits, six token pairs. -/

/-- The bits of the field `[1, 0]`. -/
def bitsA : List Bool := numBits 2 ++ (numBits 1 ++ numBits 0)

example : bitsA.length = 12 := by decide

example : decListBits bitsA = some ([1, 0], []) := by decide

/-- The specification agrees with [the encoded decoder](../Encode/Defs.lean) on these bits:
`encListWith encNat [1, 0]` coded two bits per token. -/
example : bitsA = tokensBits (encListWith encNat [1, 0]) := by decide

example : listCost [1, 0] = 15 := by decide

/-- Fifteen transitions — `listCost [1, 0]` — and the machine accepts. -/
example : ((runSteps listProgram 15 (cfg .start .len1 bitsA [] [])).map fun c =>
    (c.var, c.l)) = some (St.accept, none) := by decide

/-- The output stack is the framed field: a separator per element, a tick per unit. -/
example : ((runSteps listProgram 15 (cfg .start .len1 bitsA [] [])).map fun c =>
    c.stk Stk.out) = some (framed [1, 0]) := by decide

example : framed [1, 0] = [OutSym.sep, OutSym.sep, OutSym.tick] := by decide

/-- The input is fully consumed, the work stack is empty, and a sixteenth transition is not
available. -/
example : ((runSteps listProgram 15 (cfg .start .len1 bitsA [] [])).map fun c =>
    (c.stk Stk.inp, c.stk Stk.cnt)) = some ([], []) := by decide

example : runSteps listProgram 16 (cfg .start .len1 bitsA [] []) = none := by decide

/-- Well inside the bound the halting theorem gives for twelve bits. -/
example : 4 * bitsA.length + 1 = 49 := by decide

/-! ## A zero-length field

A bare terminator: no elements, no output, three transitions. -/

example : decListBits (numBits 0) = some (([] : List Nat), ([] : List Bool)) := by decide

example : listCost ([] : List Nat) = 3 := by decide

example : ((runSteps listProgram 3 (cfg .start .len1 (numBits 0) [] [])).map fun c =>
    (c.var, c.stk Stk.out)) = some (St.accept, ([] : List OutSym)) := by decide

/-! ## A truncated length prefix

`00` announces one unit and then the input runs out mid-prefix: the machine **rejects**, with
the tick it had already pushed still on the work stack. -/

example : decListBits [false, false] = none := by decide

example : ((runSteps listProgram 3 (cfg .start .len1 [false, false] [] [])).map fun c =>
    (c.var, c.l)) = some (St.reject, none) := by decide

example : ((runSteps listProgram 3 (cfg .start .len1 [false, false] [] [])).map fun c =>
    (c.stk Stk.cnt).length) = some 1 := by decide

example : runSteps listProgram 4 (cfg .start .len1 [false, false] [] []) = none := by decide

/-! ## A malformed element

The prefix announces one element and the element's first pair is `10` — the token `l`, not a
unary digit. The loop still dispatches to the element reader, which rejects. -/

/-- A length prefix of one, then a token that is not `u` or `s`. -/
def bitsB : List Bool := numBits 1 ++ [true, false]

example : decListBits bitsB = none := by decide

/-- Six transitions in, the machine is mid-pair at the element reader, not halted. -/
example : ((runSteps listProgram 6 (cfg .start .len1 bitsB [] [])).map fun c =>
    (c.var, c.l)) = some (St.got true, some Lbl.el2) := by decide

/-- The seventh transition rejects. -/
example : ((runSteps listProgram 7 (cfg .start .len1 bitsB [] [])).map fun c =>
    (c.var, c.l, accepts c)) = some (St.reject, none, false) := by decide

example : runSteps listProgram 8 (cfg .start .len1 bitsB [] []) = none := by decide

/-! ## A trailing suffix is preserved

A one-element field followed by the tokens `l r` — what a nested field of the grammar looks
like. The machine stops at the end of the field and leaves the rest **in its encoded form**
for the next stage. -/

/-- A field `[3]`, then two more tokens. -/
def bitsC : List Bool := numBits 1 ++ (numBits 3 ++ tokensBits [Tok.l, Tok.r])

example : decListBits bitsC = some ([3], tokensBits [Tok.l, Tok.r]) := by decide

example : listCost [3] = 14 := by decide

example : ((runSteps listProgram 14 (cfg .start .len1 bitsC [] [])).map fun c =>
    (c.var, c.stk Stk.inp)) = some (St.accept, tokensBits [Tok.l, Tok.r]) := by decide

/-- One separator and three ticks: `framed [3]`. -/
example : ((runSteps listProgram 14 (cfg .start .len1 bitsC [] [])).map fun c =>
    c.stk Stk.out) = some (framed [3]) := by decide

/-! ## The counted loop and the prefix, separately

The two stage theorems compose by `Stage.RunsTo.trans`: the prefix pushes the work ticks, the
loop consumes them one per element. Run from the middle, with the work stack already
loaded. -/

example : ((runSteps listProgram 6 (cfg .start .len1 bitsA [] [])).map fun c =>
    (c.l, (c.stk Stk.cnt).length)) = some (some Lbl.loop, 2) := by decide

/-- The prefix and the loop, chained by the sequencing lemma, with the counts adding. -/
theorem prefix_then_loop (ms : List Nat) (bs : List Bool) (o : List OutSym) :
    RunsTo listProgram (2 * ms.length + 2 + elemsCost ms)
      (cfg .start .len1 (numBits ms.length ++ (elemsBits ms ++ bs)) o [])
      (cfg .term .loop bs (framed ms ++ o) []) :=
  RunsTo.trans (len_prefix ms.length (elemsBits ms ++ bs) o [])
    (by simpa using elems_run ms bs o [])

/-! ## The lifting, exercised

The whole field program, embedded in a machine with an extra label it never visits. The run
transfers **step for step** — the same fifteen transitions, the same stacks. -/

/-- An extra label for the composite machine. -/
inductive Extra where
  /-- A label the embedded stage never jumps to. -/
  | pad
  deriving DecidableEq, Repr

/-- The field program, embedded at the `Sum.inl` labels. -/
def lifted : (Lbl ⊕ Extra) → TM2.Stmt alph (Lbl ⊕ Extra) St
  | .inl l => Stmt.relabel Sum.inl (listProgram l)
  | .inr _ => TM2.Stmt.halt

theorem extends_lifted : Extends listProgram lifted Sum.inl := fun _ => rfl

/-- **The verified field run, inside the composite machine**, at the same cost. -/
theorem lifted_success {bs : List Bool} {ms : List Nat} {rest : List Bool}
    (h : decListBits bs = some (ms, rest)) :
    runSteps lifted (listCost ms) (Cfg.mapLabel Sum.inl (cfg .start .len1 bs [] []))
      = some (Cfg.mapLabel Sum.inl (hlt .accept rest (framed ms) [])) := by
  rw [runSteps_relabel extends_lifted, listReader_success h]
  rfl

/-- And the composite machine, run by the kernel. -/
example : ((runSteps lifted 15
    (Cfg.mapLabel Sum.inl (cfg .start .len1 bitsA [] []))).map fun c =>
      (c.var, (c.stk Stk.out).length)) = some (St.accept, 3) := by decide

end Silmaril.Computability.Pds.ListStage.Examples
