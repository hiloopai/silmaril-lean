module

public import Silmaril.Wasm.Wax.Full.Elab.Simd.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # Lowering the SIMD value lane

`instruction` of `src/lib-conversion/to_wasm.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): the `Path (v128, …)` arm and the
`StructGet (obj, meth)` arm for `Simd.classify` names. The output is the text instance's
flat instruction list: the receiver, then the stack operands, then the instruction.

## Immediates

`instr` and `freeInstr` map a method or constant to its target instruction; `Thms` proves
both lossless.
* A lane index (`extract_lane`, `replace_lane`) is the literal's value.
* The sixteen shuffle indices become `TV128 ⟨.i8x16, …⟩` in decimal, as upstream prints
  them (`lane_imm`); a literal written `0x13` is the lane `19`.
* A `v128::<shape>(…)` constant keeps each lane's literal text, with a leading `-` for a
  negated lane (`literal_string`): `inf`, `-nan`, `0x1p-3`, `1_0` and `255` in an `i8x16`
  are kept as written. That is upstream's text, and the `Target.Text` resolver's input.

No vector instruction carries a hint (`Validation.check_hints`); a hint on one is
reported (`checkNoHints`).
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Simd

open Target
open Elab.Simd (Kind Free laneLiteral?)

/-! ## Immediate maps -/

/-- The target instruction of a method, given its lane immediates' values. -/
def instr (k : Kind) (lanes : List Nat) : TInstr :=
  match k with
  | .un op => .vecUnOp op
  | .bin op => .vecBinOp op
  | .tern op => .vecTernOp op
  | .shift op => .vecShift op
  | .test op => .vecTest op
  | .bitmask s => .vecBitmask s
  | .splat s => .vecSplat s
  | .extract s sg => .vecExtract s sg (lanes.headD 0)
  | .replace s => .vecReplace s (lanes.headD 0)
  | .shuffle => .vecShuffle ⟨.i8x16, lanes.map toString⟩

/-- `literal_string`: a lane literal's text. -/
def laneText (neg : Bool) (s : String) : String := if neg then "-" ++ s else s

/-- The target instruction of a `v128::` function, given the constant's lane texts. -/
def freeInstr (fr : Free) (lanes : List String) : TInstr :=
  match fr with
  | .bitselect => .vecBitselect
  | .const s => .vecConst ⟨s, lanes⟩

/-- The inverse of `instr`, for the laws: the method and its lane values. -/
def ofInstr? : TInstr → Option (Kind × List Nat)
  | .vecUnOp op => some (.un op, [])
  | .vecBinOp op => some (.bin op, [])
  | .vecTernOp op => some (.tern op, [])
  | .vecShift op => some (.shift op, [])
  | .vecTest op => some (.test op, [])
  | .vecBitmask s => some (.bitmask s, [])
  | .vecSplat s => some (.splat s, [])
  | .vecExtract s sg k => some (.extract s sg, [k])
  | .vecReplace s k => some (.replace s, [k])
  | .vecShuffle v => (v.lanes.mapM Elab.Literal.int64?).map (.shuffle, ·)
  | _ => none

/-! ## The lowering -/

section

variable {M : Type → Type} [Monad M] [MonadExcept String M]

/-- `Validation.check_hints`: a vector instruction carries no hint. -/
def checkNoHints (h : Hints) : M Unit := do
  if h.branch.isSome then
    throw "A branch hint may only prefix a conditional branch (if, br_if, or br_on_*)."
  if h.freq.isSome then
    throw "An instruction-frequency hint may only prefix a call or a control instruction."
  if h.targets.isSome then
    throw "A call-target hint may only prefix an indirect call (call_ref or call_indirect)."

def lowerAll (recur : TypedInstr → M (List TInstr)) (is : List TypedInstr) : M (List TInstr) :=
  return (← is.mapM recur).flatten

/-- `lane_imm`. -/
def laneValue (a : TypedInstr) : M Nat :=
  match a.desc with
  | .int s => match Elab.Literal.int64? s with
    | some n => pure n
    | none => throw "a lane index does not fit 64 bits"
  | _ => throw "a lane index is not an integer literal"

/-- `literal_string`. -/
def constLane (a : TypedInstr) : M String :=
  match laneLiteral? a with
  | some (neg, _, s) => pure (laneText neg s)
  | none => throw "a v128 lane is not a number literal"

/-- `receiver_is_value`. -/
def isValue (t : Typing) (recv : TypedInstr) : Bool :=
  match t.valType? recv with
  | some (.ref _) => false
  | _ => true

/-- Lower `i` if it is a SIMD value intrinsic, else `none`. `recur` lowers operands with
the full dispatcher. -/
def lower? (t : Typing) (recur : TypedInstr → M (List TInstr)) (i : TypedInstr) :
    M (Option (List TInstr)) := do
  let .call f args := i.desc | return none
  let code? : Option (List TInstr) ← match f.desc with
    | .path ns name =>
      if ns.desc != "v128" then pure none
      else match Free.ofMember? name.desc with
        | some (.const s) => pure (some [freeInstr (.const s) (← args.mapM constLane)])
        | some .bitselect => pure (some ((← lowerAll recur args) ++ [freeInstr .bitselect []]))
        | none => throw s!"unknown intrinsic `v128::{name.desc}`"
    | .structGet recv meth =>
      match Kind.ofName? meth.desc with
      | some k =>
        if !isValue t recv then pure none
        else
          let nimm := k.imm.count
          let lanes ← (args.take nimm).mapM laneValue
          pure (some ((← recur recv) ++ (← lowerAll recur (args.drop nimm)) ++ [instr k lanes]))
      | none => pure none
    | _ => pure none
  if code?.isSome then checkNoHints i.hints
  return code?

end

/-- The SIMD value lane (`Lower.Lane`). -/
def lane : LowerLane where
  name := "simd"
  run hooks i := do lower? (← read) hooks.lowerInstr i

end Silmaril.Wasm.Wax.Full.Lower.Simd
