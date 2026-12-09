module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # The shared dispatcher step recurses below every instruction

`lowerDescWith_restrict`: given lanes that each recurse below (`LaneBelow`), one dispatcher
step (`lowerDescWith`) is unchanged when its recursion is restricted to smaller
instructions. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem defaultCastWith_restrict {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr))
    (j v : TypedInstr) (typ : CastType) (h : lowerDepth v < lowerDepth i) :
    defaultCastWith (restrict i r) j v typ = defaultCastWith r j v typ := by
  simp only [defaultCastWith, restrict_of_lt r h]

/-- Finish a `cast` case once the operand's shape decides the fused-extension arm. -/
local macro "cast_tail" : tactic => `(tactic|
  simp (disch := depth_lt) only [Instr.desc, restrict_of_lt, defaultCastWith_restrict])

set_option maxHeartbeats 1000000 in
theorem lowerDescWith_restrict (lanes : List LowerLane) (hl : ∀ l ∈ lanes, LaneBelow l)
    (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    lowerDescWith lanes (restrict i r) i = lowerDescWith lanes r i := by
  have hl' : ∀ l ∈ lanes, l.run (lowerHooksOf (restrict i r)) i = l.run (lowerHooksOf r) i :=
    fun l h => hl l h i r
  rcases i with ⟨d, info, hints⟩
  simp only [lowerDescWith]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case cast v typ =>
    rcases v with ⟨vd, vi, vh⟩
    cases typ
    case ascribed t =>
      simp (disch := first | assumption | depth_lt) only [Instr.desc, restrict_of_lt]
    -- The `(e as i32) as i64_s` arm binds the operand's own operand: split the operand.
    all_goals
      simp (disch := first | assumption | depth_lt) only [Instr.desc, forIn_eq_forIn',
        lowerHooksOf_lowerInstr, hl']
      cases vd
    case signedtype.cast n s strict inner ct =>
      rcases ct with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _
      case valtype.i32 => cases n <;> cases s <;> cast_tail
      all_goals cast_tail
    case valtype.cast t inner ct =>
      rcases ct with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ <;> cast_tail
    case functype.cast nb sg inner ct =>
      rcases ct with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ <;> cast_tail
    all_goals cast_tail
  case let_ pats v =>
    rcases v with _ | v
    · simp only [Instr.desc]
    · rcases pats with _ | ⟨⟨n, ty⟩, _ | ⟨p, ps⟩⟩ <;>
        simp (disch := depth_lt) only [Instr.desc, restrict_of_lt, defaultCastWith_restrict]
  case ifAnnotation c th el =>
    rcases el with _ | el <;>
      simp (disch := depth_lt) only [Instr.desc, restrict_of_lt, mapM_restrict, Option.mapM_none,
        Option.mapM_some]
  all_goals simp (disch := first | assumption | depth_lt) only [Instr.desc, forIn_eq_forIn',
    lowerHooksOf_lowerInstr, restrict_of_lt, mapM_restrict, hl']

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
