module

public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Words.Descriptors
import Silmaril.Wasm.Jco.Real.Step.Thms

/-! Real Core calls with arbitrarily many parameters and results. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Words.Proofs

open Core Numerics Validation

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {f g : Frame} {r : Result} {a : Nat} {sig : Signature} {vs : List Val}

theorem reframe (run : Steps P host (invoke s a vs) ⟨t, g, r.toAdmin⟩) (f : Frame) :
    Steps P host ⟨s, f, (invoke s a vs).code⟩ ⟨t, f, r.toAdmin⟩ :=
  (Silmaril.Proofs.Wasm.Jco.Real.Steps.reframe run
    (Silmaril.Proofs.Wasm.Jco.Real.invoke_topOK s a vs)).2.2 f

theorem call_steps {i : FuncIdx} {fi : FuncInst H}
    (hx : f.module.funcs[i.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (run : Steps P host (invoke s a vs) ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, vals vs ++ [.plain (.call i)]⟩ ⟨t, f, r.toAdmin⟩ := by
  have cont := reframe run f
  simp only [invoke, hf, Option.map_some, Option.getD_some] at cont
  have start := (Step.call (P := P) (host := host) hx hf).steps.ctxtInstrs (vs := vs) (rest := [])
  simp only [List.append_nil] at start
  exact start.trans cont

private theorem exitLabel {n : Nat} : Step P host ⟨s, f, [.label n [] r.toAdmin]⟩ ⟨s, f, r.toAdmin⟩ := by
  cases r with
  | values => exact .labelVals
  | trap => exact .trapLabel
  | throw => exact .throwRefLabel

private theorem exitFrame {n : Nat} (len : ∀ rs, r = .values rs → rs.length = n) :
    Step P host ⟨s, f, [.frame n g r.toAdmin]⟩ ⟨s, f, r.toAdmin⟩ := by
  cases r with
  | values rs => exact .frameVals (len rs rfl)
  | trap => exact .trapFrame
  | throw => exact .throwRefFrame

theorem invoke_body {mi : ModuleInst} {fn : Func}
    (hf : s.funcs[a]? = some ⟨sig.defined, mi, .wasm fn⟩)
    (argc : vs.length = sig.inputs) (len : ∀ rs, r = .values rs → rs.length = sig.outputs)
    (body : Steps P host ⟨s, Frame.forCall mi vs fn.locals, expression fn.body⟩
      ⟨t, g, r.toAdmin⟩) : Steps P host (invoke s a vs) ⟨t, {}, r.toAdmin⟩ := by
  let rt := Ty.ofList (List.replicate sig.outputs Ty.i32)
  have start : Step P host (invoke s a vs)
      ⟨s, {}, [.frame rt.length (Frame.forCall mi vs fn.locals) [.label rt.length [] (expression fn.body)]]⟩ :=
    Step.callRefFunc (vs := vs) (c := .callRefType _) trivial hf (expand sig)
      (by simpa only [Ty.length_ofList, List.length_replicate] using argc) rfl
  rw [show rt.length = sig.outputs from by simp [rt, Ty.length_ofList]] at start
  exact start.steps.trans ((Steps.frame (body.label.tail exitLabel)).tail (exitFrame len))

private theorem typed (xs : List (BitVec 32)) :
    List.Forall₂ (ValOk s) (xs.map Val.i32) (List.replicate xs.length Ty.i32) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => rw [List.length_cons, List.replicate_succ]; exact .cons (.num _) ih

theorem invoke_ok {xs : List (BitVec 32)} (hw : Bound s a sig) (argc : xs.length = sig.inputs) :
    InvokeOk s a (operands xs) := by
  obtain ⟨mi, fn, hf⟩ := hw
  refine ⟨_, _, _, hf, expand sig, ?_⟩
  simpa only [Ty.toList_ofList, operands, List.length_reverse, argc] using typed (s := s) xs.reverse

end Silmaril.Wasm.Execution.ForthEngine.Words.Proofs
