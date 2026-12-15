module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reduction.Poll

/-! # Loop entry, back edges and exits of the emitted instructions -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {mi : ModuleInst} {idx : FuncIdx} {s t : Store H} {f : Frame}
variable {r : Result} {fuel : BitVec 32}

private theorem loopStart {body : Expr} :
    Step P host ⟨s, f, expression [.loop (.value i32) body]⟩
      ⟨s, f, [.label 0 [.loop (.value i32) body] (expression body)]⟩ :=
  .loop (vs := []) (t₁ := []) (t₂ := [.num (.int .i32)]) rfl rfl

private theorem loopBack {cont : Expr} {rest : List Admin} :
    Step P host ⟨s, f, [.label 0 cont (.plain (.br ⟨0⟩) :: rest)]⟩ ⟨s, f, expression cont⟩ :=
  .brLabelZero (vs' := []) (vs := []) rfl rfl

private abbrev driveFrame (mi : ModuleInst) := Frame.forCall mi [] [i32]

/-- A continuing iteration contains at least the loop-entry step. -/
theorem driveMore (h : StepCall P host mi idx s t (status 0)) :
    ∃ c, Step P host (driveStart mi idx s) c ∧ Steps P host c (driveStart mi idx t) := by
  have hp := pollAgain (f := driveFrame mi) (i := ⟨0⟩) (k := ⟨0⟩) h rfl (by exact Nat.zero_lt_one)
  exact ⟨_, loopStart, hp.label.tail loopBack⟩

theorem driveStop (h : StepCall P host mi idx s t r) (done : Stops r) :
    ∃ g, Steps P host (driveStart mi idx s) ⟨t, g, r.toAdmin⟩ := by
  obtain ⟨g, hp⟩ := pollDone (f := driveFrame mi) (i := ⟨0⟩) (k := ⟨0⟩) h rfl Nat.zero_lt_one done
  exact ⟨g, (hp.label.tail labelDone).head loopStart⟩

theorem driveInside (h : StepDiverges P host mi idx s) : Diverges P host (driveStart mi idx s) :=
  InfiniteTrace.fold loopStart (pollDiverges (f := driveFrame mi) h rfl).label

private abbrev runFrame (mi : ModuleInst) (x : BitVec 32) := Frame.forCall mi [.i32 x] [i32]

private abbrev live (idx : FuncIdx) : Expr :=
  [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .sub, .localSet ⟨0⟩] ++ poll idx ⟨1⟩ ⟨1⟩

private theorem checkFuel :
    Steps P host (runStart mi idx s fuel)
      ⟨s, runFrame mi fuel, [.label 0 (runBody idx)
        [constI32 fuel, .plain (.if_ (.value i32) (live idx) [.intConst .i32 0])]]⟩ := by
  have get : Step P host ⟨s, runFrame mi fuel, [.plain (.localGet ⟨0⟩)]⟩
      ⟨s, runFrame mi fuel, [constI32 fuel]⟩ := .variable (.localGet rfl)
  exact (withRest get.steps _).label.head loopStart

private theorem enterBlock {body : Expr} :
    Step P host ⟨s, f, [.plain (.block (.value i32) body)]⟩
      ⟨s, f, [.label 1 [] (expression body)]⟩ :=
  .block (vs := []) (t₁ := []) (t₂ := [.num (.int .i32)]) rfl rfl

theorem pause :
    Steps P host (runStart mi idx s 0) ⟨s, Frame.forCall mi [.i32 0] [i32], (status 0).toAdmin⟩ := by
  refine (checkFuel.tail (.ctxtLabel .ifFalse) |>.tail (.ctxtLabel enterBlock) |>.tail
    (.ctxtLabel (labelDone (r := status 0)))).tail labelDone

private theorem consume :
    Steps P host ⟨s, runFrame mi fuel, expression (live idx)⟩
      ⟨s, runFrame mi (fuel - 1), expression (poll idx ⟨1⟩ ⟨1⟩)⟩ := by
  let tail := expression (poll idx ⟨1⟩ ⟨1⟩)
  have get : Step P host ⟨s, runFrame mi fuel, [.plain (.localGet ⟨0⟩)]⟩
      ⟨s, runFrame mi fuel, [constI32 fuel]⟩ := .variable (.localGet rfl)
  refine (withRest get.steps
    (constI32 1 :: .plain (.intBinOp .i32 .sub) :: .plain (.localSet ⟨0⟩) :: tail)).trans ?_
  refine (withRest (Step.numeric (.intBinOp (t := .i32) (op := .sub) (x := fuel) (y := 1)
    (z := (fuel - 1 : BitVec 32)) rfl)).steps (.plain (.localSet ⟨0⟩) :: tail)).trans ?_
  exact withRest (Step.variable (.localSet (v := .i32 (fuel - 1)) (x := ⟨0⟩)
    (by exact Nat.zero_lt_succ _))).steps tail

private theorem runEnter (nz : fuel ≠ 0) :
    Steps P host (runStart mi idx s fuel)
      ⟨s, runFrame mi (fuel - 1), [.label 0 (runBody idx)
        [.label 1 [] (expression (poll idx ⟨1⟩ ⟨1⟩))]]⟩ :=
  ((checkFuel.tail (.ctxtLabel (.ifTrue nz))).tail (.ctxtLabel enterBlock)).trans consume.label.label

theorem runMore (nz : fuel ≠ 0) (h : StepCall P host mi idx s t (status 0)) :
    Steps P host (runStart mi idx s fuel) (runStart mi idx t (fuel - 1)) := by
  have hp := pollAgain (f := runFrame mi (fuel - 1)) (i := ⟨1⟩) (k := ⟨1⟩) h rfl (Nat.lt_succ_self 1)
  refine ((runEnter nz).trans hp.label.label |>.tail
    (.ctxtLabel (.brLabelSucc (vs := []) (l := ⟨1⟩) Nat.zero_lt_one))).tail loopBack

theorem runStop (nz : fuel ≠ 0) (h : StepCall P host mi idx s t r) (done : Stops r) :
    ∃ g, Steps P host (runStart mi idx s fuel) ⟨t, g, r.toAdmin⟩ := by
  obtain ⟨g, hp⟩ := pollDone (f := runFrame mi (fuel - 1)) (i := ⟨1⟩) (k := ⟨1⟩) h rfl
    (by exact Nat.lt_succ_self 1) done
  exact ⟨g, ((runEnter nz).trans hp.label.label |>.tail (.ctxtLabel labelDone)).tail labelDone⟩

theorem runInside (nz : fuel ≠ 0) (h : StepDiverges P host mi idx s) :
    Diverges P host (runStart mi idx s fuel) :=
  InfiniteTrace.of_steps (runEnter nz) (pollDiverges (f := runFrame mi (fuel - 1)) h rfl).label.label

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
