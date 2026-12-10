module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec

/-!
# Public Definitions for the Bidirectional VEX ↔ Ghidra Bridge Boundary

Small public definitions shared by the `Thms` header and the monotonicity/refinement proofs.
All operational semantics live in `Vex.lean`, `TranslateLength.lean`, and `TranslateCodec.lean`.
-/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Monotonicity
open Silmaril.Machine.Ghidra.Varint.Codec (State Layout)
open Silmaril.Machine.Ghidra.Varint.Short (Call)

/-- Extract the list of `(pc, len)` `MarkSpan`s from a VEX block's `delta = 0` `.mark` statements. -/
def extractBlockMarks (b : Vex.Raw.Block) : List MarkSpan :=
  b.statements.filterMap fun st => match st with | .mark a l 0 => some ⟨a, l⟩ | _ => none

/-- Run a Ghidra length instruction list from entry PC `0` with opaque caller state `σ`,
observing only unsigned 32-bit `EAX` and unchanged `caller`. -/
def runGhidraLength {σ : Type} (prog : List Instr) (fuel : Nat) (x : UInt64)
    (caller : σ) : Except Fault (UInt64 × σ) := do
  let r ← execute prog fuel 0 { rdi := x.toNat }
  return ((r.rax % modulus 4).toUInt64, caller)

/-- A `Monotonicity.Program Short.Call` is admitted and every reached call succeeds in
`Short.callSpec` from `(s, l)`. Used to state the exact proved source-success boundary
without making false claims about arbitrary VEX/Ghidra fault equivalence. -/
def SucceededOn : Program Call → State → Layout → Prop
  | .skip, _, _ => True
  | .call c, s, l => c.allowed s l ∧ ∃ r, Short.callSpec c s l = .ok r
  | .choice p q, s, l => SucceededOn p s l ∧ SucceededOn q s l
  | .seq p q, s, l => SucceededOn p s l ∧
      ∀ ns t, Monotonicity.spec p s l (.ok (ns, t)) → SucceededOn q t l

/-- Scoped successful-outcome `Machine Call` for a pair of VEX programs (length + codec). -/
def vexBridgeMachine (lenBlocks codecBlocks : List Vex.Raw.Block)
    (lenFuel codecFuel : Nat) : Machine Call :=
  fun c s l h =>
    c.allowed s l ∧
    match c with
    | .length x => ∃ r, Vex.runLength lenBlocks lenFuel x s = .ok r ∧ h = .ok r
    | .put x => ∃ r, Vex.invokeCodec codecBlocks .put l x s codecFuel = .ok r ∧ h = .ok r
    | .get => ∃ r, Vex.invokeCodec codecBlocks .get l 0 s codecFuel = .ok r ∧ h = .ok r

/-- Scoped successful-outcome `Machine Call` for a pair of Ghidra programs (length + codec). -/
def ghidraBridgeMachine (lenProg : List Instr) (codecProg : List Codec.Instr)
    (lenFuel codecFuel : Nat) : Machine Call :=
  fun c s l h =>
    c.allowed s l ∧
    match c with
    | .length x => ∃ r, runGhidraLength lenProg lenFuel x s = .ok r ∧ h = .ok r
    | .put x => ∃ r, Codec.invoke codecProg .put l x s codecFuel = .ok r ∧ h = .ok r
    | .get => ∃ r, Codec.invoke codecProg .get l 0 s codecFuel = .ok r ∧ h = .ok r

/-- Concrete backed domain for `Monotonicity.mix w x` (`x < 16384`). -/
def mixReady : Domain :=
  fun s l => l.valid ∧ Short.backed s l.buffer 2 ∧ Short.backed s l.result 8

/-- Concrete inhabited witness for `mixReady`. -/
def mixWitnessState : State := { bytes := Array.replicate 64 (some 0) }
def mixWitnessLayout : Layout := ⟨16, 32, 56⟩

end Silmaril.Machine.Ghidra.Varint.VexGhidra
