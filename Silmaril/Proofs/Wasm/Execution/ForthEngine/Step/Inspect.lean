module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Operand
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Branch

/-! Read-only inspection of the resident program counter and data stack. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {i : Cell}

theorem depth_eval (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im) :
    EvalExpr P host s f depthBody s f [.i32 (im (.hdr .sp))] :=
  term_eval (t := sp) (args := []) hm hr.positive hr.limit (fun _ => hr.load) (by simp) trivial

theorem pc_eval (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im) :
    EvalExpr P host s f pcBody s f [.i32 (im (.hdr .pc))] :=
  term_eval (t := pc) (args := []) hm hr.positive hr.limit (fun _ => hr.load) (by simp) trivial

private theorem extend {x : Cell} : Core.Step P host
    ⟨s, f, [constI32 x, .plain (.convert (.extend .unsigned))]⟩
    ⟨s, f, vals [.i64 (x.setWidth 64)]⟩ := by
  apply Core.Step.numeric
  apply NumericStep.convert (op := .extend .unsigned)
  unfold convertP
  cases P.nan with
  | canonical => rfl
  | spec => exact convertRel_self (.extend .unsigned) x

theorem peek_eval (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (ha : f.locals.take 1 = [some (.i32 i)]) :
    EvalExpr P host s f peekBody s f [.i64 (peekValue im i)] := by
  have cmp : EvalExpr P host s f (compare .lt (.arg ⟨0⟩) sp) s f
      [.i32 (bool32 (decide (i.toNat < (im (.hdr .sp)).toNat)))] :=
    compare_eval (args := [i]) .lt hm hr.positive hr.limit (fun _ => hr.load) ha
      (show 0 < 1 by decide) trivial
  apply branch_steps (r := .values [.i64 (peekValue im i)]) (ty := .i64) cmp
  by_cases hi : i.toNat < (im (.hdr .sp)).toNat
  · simp [hi, peekValue, bool32]
    exact pre (term_eval (args := [i]) hm hr.positive hr.limit (fun _ => hr.load) ha (peek_safe live hi))
      extend.steps
  · simp [hi, peekValue, bool32]
    exact .refl

theorem peek_refused_iff (im : Image) (i : Cell) :
    peekValue im i = -1 ↔ (im (.hdr .sp)).toNat ≤ i.toNat := by
  have ne (x : Cell) : x.setWidth 64 ≠ -1 := by
    intro eq
    have val := congrArg BitVec.toNat eq
    rw [BitVec.toNat_setWidth_of_le (by decide)] at val
    change x.toNat = 2^64 - 1 at val
    have := x.isLt
    omega
  unfold peekValue
  split
  · exact ⟨fun eq => (ne _ eq).elim, fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
