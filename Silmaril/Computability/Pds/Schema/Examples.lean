module

public import Silmaril.Computability.Pds.Schema.Thms

/-!
# The production machine, run

The kernel executes the composite machine on the bits of a real `Encode.encTarget`, on a
malformed location, on a malformed field after a good location, and on a target with a
trailing suffix. The handoff from the location stage to the field's entry label is exhibited
as a configuration.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Schema.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.ListStage
open Silmaril.Computability.Pds.Schema
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## A real target

The target `⟨1, [2, 0]⟩`: location one, replacement word `[2, 0]`. Eighteen bits. -/

/-- The bits of the target `⟨1, [2, 0]⟩`. -/
def bitsT : List Bool := targetBits 1 [2, 0]

/-- **The machine's input is the grammar's encoding**: these bits are literally
`Encode.encTarget ⟨1, [2, 0]⟩` under the two-bits-per-token coding. -/
example : bitsT = tokensBits (encTarget ⟨1, [2, 0]⟩) := by decide

example : bitsT.length = 18 := by decide

example : decTargetBits bitsT = some ((1, [2, 0]), []) := by decide

/-- The specification is the grammar's decoder, through the coding. -/
example : decTargetBits (tokensBits (encTarget ⟨1, [2, 0]⟩))
    = ((decTarget (encTarget ⟨1, [2, 0]⟩)).map fun p =>
        ((p.1.location, p.1.push), tokensBits p.2)) := by decide

example : targetCost 1 [2, 0] = 21 := by decide

/-- Twenty-one transitions and the machine accepts. -/
example : ((runSteps targetProgram 21
    (cfgG .start (Sum.inl NLbl.n1) bitsT [] [])).map fun c => (c.var, c.l))
    = some (St.accept, none) := by decide

/-- The output is the serialized target: the field's framing extended by the location. -/
example : ((runSteps targetProgram 21
    (cfgG .start (Sum.inl NLbl.n1) bitsT [] [])).map fun c => c.stk Stk.out)
    = some (framed (1 :: [2, 0])) := by decide

example : framed (1 :: [2, 0])
    = [OutSym.sep, OutSym.sep, OutSym.tick, OutSym.tick, OutSym.sep, OutSym.tick] := by
  decide

/-- Both other stacks are empty and a twenty-second transition is unavailable. -/
example : ((runSteps targetProgram 21
    (cfgG .start (Sum.inl NLbl.n1) bitsT [] [])).map fun c =>
      (c.stk Stk.inp, c.stk Stk.cnt)) = some ([], []) := by decide

example : runSteps targetProgram 22 (cfgG .start (Sum.inl NLbl.n1) bitsT [] []) = none := by
  decide

/-- Well inside the uniform bound for eighteen bits. -/
example : 4 * bitsT.length + 3 = 75 := by decide

/-! ## The handoff

After the location stage the machine sits at the **field's own entry label** in state
`start` — the configuration `ListStage.listReader_run` assumes — with the location already
serialized on the output stack. This is the return-to-continuation, as a computed
configuration. -/

example : ((runSteps targetProgram 4
    (cfgG .start (Sum.inl NLbl.n1) bitsT [] [])).map fun c => (c.var, c.l, c.stk Stk.out))
    = some (St.start, some (Sum.inr Lbl.len1), [OutSym.sep, OutSym.tick]) := by decide

/-- And the handoff theorem, instantiated: the location stage's exact run. -/
theorem loc_handoff (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo targetProgram (2 * 1 + 2) (cfgG .start (Sum.inl NLbl.n1) (numBits 1 ++ bs) o c)
      (cfgG .start (Sum.inr Lbl.len1) bs
        (OutSym.sep :: (List.replicate 1 OutSym.tick ++ o)) c) :=
  numStage_run loc1_eq loc2_eq 1 bs o c

/-! ## A malformed location

A leading `true` is not a unary digit: the location stage rejects in two transitions, before
the field is ever entered. -/

example : decTargetBits [true, false, false, true] = none := by decide

example : ((runSteps targetProgram 2
    (cfgG .start (Sum.inl NLbl.n1) [true, false, false, true] [] [])).map fun c =>
      (c.var, c.l)) = some (St.reject, none) := by decide

/-! ## A malformed field after a good location

The location reads, control passes to the field, and the field's truncated length prefix
rejects — with the work tick it had pushed still on the work stack. -/

/-- A location of zero, then `00`: a length prefix that runs out. -/
def bitsU : List Bool := numBits 0 ++ [false, false]

example : decTargetBits bitsU = none := by decide

example : ((runSteps targetProgram 5
    (cfgG .start (Sum.inl NLbl.n1) bitsU [] [])).map fun c =>
      (c.var, c.l, (c.stk Stk.cnt).length)) = some (St.reject, none, 1) := by decide

/-! ## A trailing suffix is preserved

The empty target `⟨0, []⟩` followed by the token `r` — what a nested field of the grammar
looks like. The machine stops at the end of the production and leaves the rest **encoded**
for the next field. -/

/-- The target `⟨0, []⟩`, then one more token. -/
def bitsV : List Bool := targetBits 0 [] ++ tokensBits [Tok.r]

example : decTargetBits bitsV = some ((0, []), tokensBits [Tok.r]) := by decide

example : targetCost 0 [] = 5 := by decide

example : ((runSteps targetProgram 5
    (cfgG .start (Sum.inl NLbl.n1) bitsV [] [])).map fun c =>
      (c.var, c.stk Stk.inp, c.stk Stk.out))
    = some (St.accept, tokensBits [Tok.r], framed [0]) := by decide

/-! ## From the `Program` initialization path -/

example : (Turing.initList targetReader bitsT).stk Stk.inp = bitsT := rfl

example : ((runSteps targetProgram 21 (Turing.initList targetReader bitsT)).map fun c =>
    (c.var, c.stk Stk.out)) = some (St.accept, framed (1 :: [2, 0])) := by
  rw [initList_eq]
  decide

end Silmaril.Computability.Pds.Schema.Examples
