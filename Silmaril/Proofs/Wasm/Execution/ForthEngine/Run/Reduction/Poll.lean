module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Defs

/-! # One step call and its status test inside either loop -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {mi : ModuleInst} {idx : FuncIdx} {s t : Store H} {f : Frame}
variable {r : Result} {x : BitVec 32} {i : LocalIdx} {k : LabelIdx}

theorem withRest {g : Frame} {is js : List Admin}
    (h : Steps P host ⟨s, f, is⟩ ⟨t, g, js⟩) (rest : List Admin) :
    Steps P host ⟨s, f, is ++ rest⟩ ⟨t, g, js ++ rest⟩ :=
  h.ctxtInstrs (vs := [])

theorem labelDone {n : Nat} {cont : Expr} :
    Step P host ⟨s, f, [.label n cont r.toAdmin]⟩ ⟨s, f, r.toAdmin⟩ := by
  cases r with
  | values vs => exact .labelVals
  | throw a => exact .throwRefLabel
  | trap => exact .trapLabel

private theorem pollCall (h : StepCall P host mi idx s t r) (hf : f.module = mi) :
    Steps P host ⟨s, f, expression (poll idx i k)⟩
      ⟨t, f, r.toAdmin ++ expression [.localTee i, .intTestOp .i32 .eqz, .brIf k, .localGet i]⟩ :=
  withRest (h f hf) _

private theorem testStatus (h : StepCall P host mi idx s t (status x)) (hf : f.module = mi)
    (hi : i.toNat < f.locals.length) :
    Steps P host ⟨s, f, expression (poll idx i k)⟩
      ⟨t, f.setLocal i (.i32 x), [constI32 (intTestOp .i32 .eqz x), .plain (.brIf k), .plain (.localGet i)]⟩ := by
  refine (pollCall h hf).trans ?_
  let rest := expression [.intTestOp .i32 .eqz, .brIf k, .localGet i]
  refine (withRest (Step.variable (.localTee (v := .i32 x) (x := i))).steps rest).trans ?_
  refine ((Step.variable (.localSet (v := .i32 x) hi)).steps.ctxtInstrs (vs := [.i32 x])
    (rest := rest)).trans ?_
  exact withRest (Step.numeric (.intTestOp (t := .i32) (op := .eqz) (x := x))).steps
    [.plain (.brIf k), .plain (.localGet i)]

theorem pollAgain (h : StepCall P host mi idx s t (status 0)) (hf : f.module = mi)
    (hi : i.toNat < f.locals.length) :
    Steps P host ⟨s, f, expression (poll idx i k)⟩
      ⟨t, f.setLocal i (.i32 0), expression [.br k, .localGet i]⟩ := by
  refine (testStatus h hf hi).trans ?_
  exact withRest (Step.brIfTrue (l := k) (by decide : (1 : BitVec 32) ≠ 0)).steps [.plain (.localGet i)]

theorem pollDone (h : StepCall P host mi idx s t r) (hf : f.module = mi)
    (hi : i.toNat < f.locals.length) (done : Stops r) :
    ∃ g, Steps P host ⟨s, f, expression (poll idx i k)⟩ ⟨t, g, r.toAdmin⟩ := by
  cases done with
  | trap =>
    exact ⟨f, (pollCall h hf).tail (.trapInstrs (vs := []) (.inr (List.cons_ne_nil _ _)))⟩
  | throw a =>
    exact ⟨f, (pollCall h hf).tail (.throwRefInstrs (vs := []) (.inr (List.cons_ne_nil _ _)))⟩
  | @code x hx =>
    refine ⟨f.setLocal i (.i32 x), (testStatus h hf hi).trans ?_⟩
    have test : intTestOp .i32 .eqz x = 0 := by
      change bool32 (x == (0 : BitVec 32)) = 0
      simp [bool32]; exact hx
    rw [test]
    refine (withRest (Step.brIfFalse (l := k)).steps [.plain (.localGet i)]).tail ?_
    exact .variable (.localGet (v := .i32 x) (by simp [Frame.local?, Frame.setLocal, hi]))

theorem pollDiverges (h : StepDiverges P host mi idx s) (hf : f.module = mi) :
    Diverges P host ⟨s, f, expression (poll idx i k)⟩ := by
  let rest := expression [.localTee i, .intTestOp .i32 .eqz, .brIf k, .localGet i]
  refine InfiniteTrace.map (S := Step P host) (fun c : Config H => { c with code := c.code ++ rest }) ?_ (h f hf)
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ hs
  exact Step.ctxtInstrs (vs := []) hs (.inr (List.cons_ne_nil _ _))

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
