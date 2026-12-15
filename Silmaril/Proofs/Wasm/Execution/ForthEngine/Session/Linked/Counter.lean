module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter
public import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Thms
import Silmaril.Wasm.Execution.ForthLinked.Thms
import Silmaril.Wasm.Execution.Core.Properties

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter.Proofs

open Core Numerics Validation SingleThreaded SingleThreaded.Det
open ForthVM (Cell)
variable {P : Profile} {host : HostSemantics Nat}

theorem loaded (o : GrowOracle) :
    Loaded (profile o) noHost ⟨{}, module, []⟩ ⟨provider 0, dictionary⟩ ∧
    Loaded (profile o) noHost ⟨provider 0, ForthLinked.module, [.func 0]⟩
      ⟨store 0, ForthLinked.modInst 0 1⟩ := by
  have h : Loaded (profile o) noHost ⟨{}, module, []⟩ ⟨provider 0, dictionary⟩ :=
    Loaded.of_start (n := 16) (by constructor <;> simp) (by rfl')
  have imp : ExternAddrOk (provider 0) (.func 0) (.func ForthLinked.wordType) :=
    .func (fi := ⟨ForthLinked.wordType, dictionary, .wasm word⟩) rfl
  exact ⟨h, ⟨h.after, ⟨_, ForthLinked.valid, .cons imp .nil⟩,
    ⟨_, _, ForthLinked.instantiate _ _ imp, ⟨.refl, rfl⟩, rfl⟩, ForthLinked.linked_ok h.after imp⟩⟩

private def frame (x : Cell) := Frame.forCall dictionary [.i32 x] []

private theorem inc (n x : Cell) :
    Steps P host ⟨store n, frame x, expression
      [.globalGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .add, .globalSet ⟨0⟩]⟩
      ⟨store (n + 1), frame x, []⟩ := by
  have hg : (store n).global? (frame x) ⟨0⟩ = some (1, global n) := rfl
  have get : Step P host _ _ := .variable (.globalGet hg)
  have add : Step P host ⟨store n, frame x, [constI32 n, constI32 1, .plain (.intBinOp .i32 .add)]⟩
      ⟨store n, frame x, [constI32 (n + 1)]⟩ := .numeric (.intBinOp rfl)
  have set : Step P host _ _ := .variable (.globalSet (v := .i32 (n + 1)) hg)
  exact ((get.steps.ctxtInstrs (vs := []) (rest := expression
    [.intConst .i32 1, .intBinOp .i32 .add, .globalSet ⟨0⟩])).trans
      (add.steps.ctxtInstrs (vs := []) (rest := [.plain (.globalSet ⟨0⟩)]))).tail set

private def suffix : Expr := [.localGet ⟨0⟩, .globalGet ⟨0⟩, .intBinOp .i32 .add]

private theorem sum (n x : Cell) :
    Steps P host ⟨store n, frame x, expression suffix⟩ ⟨store n, frame x, [constI32 (x + n)]⟩ := by
  have loc : Step P host ⟨store n, frame x, [.plain (.localGet ⟨0⟩)]⟩
      ⟨store n, frame x, [constI32 x]⟩ := .variable (.localGet (v := .i32 x) rfl)
  have hg : (store n).global? (frame x) ⟨0⟩ = some (1, global n) := rfl
  have get : Step P host _ _ := .variable (.globalGet hg)
  exact ((loc.steps.ctxtInstrs (vs := []) (rest := expression [.globalGet ⟨0⟩, .intBinOp .i32 .add])).trans
    (get.steps.ctxtInstrs (vs := [.i32 x]) (rest := [.plain (.intBinOp .i32 .add)]))).tail
      (.numeric (.intBinOp rfl))

private def guard : Instr := .if_ .empty [.unreachable] []

private theorem test (n x : Cell) :
    Steps P host ⟨store n, frame x, expression [.localGet ⟨0⟩, .intTestOp .i32 .eqz]⟩
      ⟨store n, frame x, [constI32 (bool32 (x == 0))]⟩ := by
  have get : Step P host ⟨store n, frame x, [.plain (.localGet ⟨0⟩)]⟩
      ⟨store n, frame x, [constI32 x]⟩ := .variable (.localGet (v := .i32 x) rfl)
  exact (get.steps.ctxtInstrs (vs := []) (rest := [.plain (.intTestOp .i32 .eqz)])).tail
    (.numeric .intTestOp)

private theorem body (n x : Cell) :
    Steps P host ⟨store n, frame x, expression word.body⟩
      ⟨store (n + 1), frame x, (answer n x).toAdmin⟩ := by
  let k := n + 1
  have pre := ((inc (P := P) (host := host) n x).ctxtInstrs (vs := [])
    (rest := expression [.localGet ⟨0⟩, .intTestOp .i32 .eqz])).trans (test k x)
  refine (Steps.ctxtInstrs pre (vs := []) (rest := expression (guard :: suffix))).trans ?_
  have block (arm : Expr) : Step P host ⟨store k, frame x, [.plain (.block .empty arm)]⟩
      ⟨store k, frame x, [.label 0 [] (expression arm)]⟩ :=
    .block (vs := []) (t₁ := []) (t₂ := []) rfl rfl
  by_cases hx : x = 0
  · have branch : Step P host ⟨store k, frame x, [constI32 (bool32 (x == 0)), .plain guard]⟩
        ⟨store k, frame x, [.plain (.block .empty [.unreachable])]⟩ :=
      .ifTrue (by simp [hx, bool32])
    have fail : Step P host ⟨store k, frame x, [.plain .unreachable]⟩ ⟨store k, frame x, [.trap]⟩ :=
      .parametric .unreachable
    have h := ((branch.steps.tail (block _)).trans (fail.steps.label)).tail .trapLabel
    rw [answer, ite_eq_left hx]
    exact (Steps.ctxtInstrs h (vs := []) (rest := expression suffix)).tail
      (.trapInstrs (vs := []) (rest := expression suffix) (.inr (by simp [suffix, expression])))
  · have branch : Step P host ⟨store k, frame x, [constI32 (bool32 (x == 0)), .plain guard]⟩
        ⟨store k, frame x, [.plain (.block .empty [])]⟩ := by
      have : bool32 (x == 0) = 0 := by simp [bool32]; exact hx
      rw [this]
      exact .ifFalse
    have h := (branch.steps.tail (block [])).tail (.labelVals (vs := []))
    rw [answer, ite_eq_right hx]
    exact (Steps.ctxtInstrs h (vs := []) (rest := expression suffix)).trans (sum k x)

theorem word_steps (n x : Cell) :
    Steps P host (invoke (store n) 0 [.i32 x]) ⟨store (n + 1), {}, (answer n x).toAdmin⟩ := by
  have hf : (store n).funcs[0]? = some ⟨ForthLinked.wordType, dictionary, .wasm word⟩ := rfl
  have he : Expand ForthLinked.wordType (Ty.funcOf [.i32] [.i32]) := Expand.iff.mpr rfl
  have start : Step P host (invoke (store n) 0 [.i32 x])
      ⟨store n, {}, [.frame 1 (frame x) [.label 1 [] (expression word.body)]]⟩ :=
    Step.callRefFunc (vs := [.i32 x]) (c := .callRefType _) trivial hf he rfl rfl
  have run := body (P := P) (host := host) n x
  unfold answer at run ⊢
  split at run
  · rename_i hx
    rw [ite_eq_left hx]
    exact start.steps.trans ((Steps.frame (run.label.tail .trapLabel)).tail .trapFrame)
  · rename_i hx
    rw [ite_eq_right hx]
    exact start.steps.trans ((Steps.frame (run.label.tail .labelVals)).tail (.frameVals rfl))

theorem reusable (o : GrowOracle) : Reusable o 0 (fun s => ∃ n, s = store n) := by
  rintro _ x ⟨n, rfl⟩
  refine ⟨_, _, word_steps n x, ⟨n + 1, rfl⟩, ?_⟩
  unfold answer
  split
  · exact .inr (.inl rfl)
  · exact .inl ⟨_, rfl⟩

theorem source_trace (o : GrowOracle) :
    Run (eval (profile o) noHost 0) (store 0) queries (store 3) replies := by
  let run := ForthLinked.Runs (profile o) (noHost (H := Nat)) 0
  have trap : run (store 0) 7 (.one 0) (store 1) .trap :=
    .abrupt (tail := none) rfl (word_steps 0 0) (.inl rfl)
  have under : run (store 1) 0x72 (.one 7) (store 1) (.values [.i64 (-2)]) :=
    .next (st' := .empty) rfl (.empty rfl)
  have two : run (store 1) 0x77 (.one 7) (store 3) (.values [.i64 12]) :=
    .word (tail := none) (y := 9) rfl (word_steps 1 7)
      (.word (tail := none) (y := 12) rfl (word_steps 2 9) (.answer rfl))
  exact .cons ⟨_, trap, rfl⟩ (.cons ⟨_, under, rfl⟩ (.cons ⟨_, two, rfl⟩ (.nil _)))

end Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter.Proofs
