module

public import Silmaril.Computability.Pds.Work.Thms

/-!
# The validator, run

The kernel executes the validator on serialized root-scope data: an index that is in the
declared list, one that is not, one whose **tag** differs, an empty list, and malformed and
trailing input. The two rejections are visibly different events — one halts inside a field,
the other after the whole scan.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Work.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Turing

/-- The bits of a root-scope instance: a tagged index, then the declared states. -/
def bitsOf (x : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) : List Bool :=
  tokensBits (encState x ++ encListWith encState ss)

/-- Run the machine to its halt, reporting the step count and the state. -/
def probe (bs : List Bool) : Option (Nat × St) :=
  (List.range 400).findSome? fun k =>
    match runSteps scopeProgram k (cfg .start WLbl.kt1 bs [] noCtr) with
    | none => none
    | some c => if c.l = none then some (k, c.var) else none

/-! ## In scope

`inr 1` is among the declared states `[inl 0, inr 1]`: twenty-two bits, and the machine
accepts after fifty-eight transitions. -/

example : (bitsOf (Sum.inr 1) [Sum.inl 0, Sum.inr 1]).length = 22 := by decide

/-- The validator's input is the grammar's own serialization. -/
example : bitsOf (Sum.inr 1) [Sum.inl 0, Sum.inr 1]
    = encScope (Sum.inr 1, [Sum.inl 0, Sum.inr 1]) := by decide

example : specScope (bitsOf (Sum.inr 1) [Sum.inl 0, Sum.inr 1])
    = some ((Sum.inr 1, [Sum.inl 0, Sum.inr 1]), []) := by decide

example : scopeOk (bitsOf (Sum.inr 1) [Sum.inl 0, Sum.inr 1]) = true := by decide

example : probe (bitsOf (Sum.inr 1) [Sum.inl 0, Sum.inr 1]) = some (58, St.accept) := by
  decide

/-- Comfortably inside the proved quadratic bound. -/
example : scopeBound 22 = 6336 := by decide

/-- The match is found at the second item, with the key restored for it. -/
example : countMatches (Sum.inr 1) [Sum.inl 0, Sum.inr 1] = 1 := by decide

/-! ## Out of scope

The same index against `[inl 1, inl 0]`: the whole scan runs — nothing is found — and the
machine rejects **at the verdict**, fifty-six transitions in. Note the first item has the same
*number* and a different **tag**, which the tag comparison catches. -/

example : scopeOk (bitsOf (Sum.inr 1) [Sum.inl 1, Sum.inl 0]) = false := by decide

example : probe (bitsOf (Sum.inr 1) [Sum.inl 1, Sum.inl 0]) = some (56, St.reject) := by
  decide

example : countMatches (Sum.inr 1) [Sum.inl 1, Sum.inl 0] = 0 := by decide

/-- An empty declared list: nine transitions, rejected at the verdict. -/
example : scopeOk (bitsOf (Sum.inl 0) []) = false := by decide

example : probe (bitsOf (Sum.inl 0) []) = some (9, St.reject) := by decide

/-- A longer list, matching at the end. -/
example : scopeOk (bitsOf (Sum.inl 2) [Sum.inl 0, Sum.inl 1, Sum.inl 2]) = true := by decide

example : probe (bitsOf (Sum.inl 2) [Sum.inl 0, Sum.inl 1, Sum.inl 2])
    = some (85, St.accept) := by decide

/-! ## Malformed and trailing input

A truncated encoding fails **inside a field** — eight transitions, long before the scan would
end — and trailing bits are read and rejected at the finish. Neither is a scope failure. -/

example : scopeOk ((bitsOf (Sum.inl 0) [Sum.inl 0]).take 7) = false := by decide

example : probe ((bitsOf (Sum.inl 0) [Sum.inl 0]).take 7) = some (8, St.reject) := by decide

example : scopeOk (bitsOf (Sum.inl 0) [Sum.inl 0] ++ [false, false]) = false := by decide

example : probe (bitsOf (Sum.inl 0) [Sum.inl 0] ++ [false, false])
    = some (26, St.reject) := by decide

/-- A `u` token where a tag was expected. -/
example : scopeOk (tokensBits [Tok.u, Tok.s]) = false := by decide

example : scopeOk ([] : List Bool) = false := by decide

/-! ## The work stacks, mid-scan

Twenty transitions into the first run the key is tallied, the loop counter holds the remaining
items, and the comparison stacks are in play. -/

example : ((runSteps scopeProgram 12
    (cfg .start WLbl.kt1 (bitsOf (Sum.inr 1) [Sum.inl 0, Sum.inr 1]) [] noCtr)).map fun c =>
      ((c.stk (Stk.ctr .key)).length, (c.stk (Stk.ctr .keyTag)).length,
        (c.stk (Stk.ctr .c0)).length)) = some (1, 1, 2) := by decide

/-- And by the end every work stack is empty again except the flag, which the verdict
consumes. -/
example : ((runSteps scopeProgram 56
    (cfg .start WLbl.kt1 (bitsOf (Sum.inr 1) [Sum.inl 0, Sum.inr 1]) [] noCtr)).map fun c =>
      ((c.stk (Stk.ctr .item)).length, (c.stk (Stk.ctr .aux)).length,
        (c.stk (Stk.ctr .flag)).length)) = some (0, 0, 1) := by decide

end Silmaril.Computability.Pds.Work.Examples
