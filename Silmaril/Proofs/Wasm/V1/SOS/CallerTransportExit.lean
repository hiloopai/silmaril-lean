module
public import Silmaril.Wasm.V1.SOS.CallerTransport.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerTransport.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det
open HostTransport (NativeResult)

 def runningCode : Bool → List Admin
  | false => [.plain (.call ⟨0⟩)]
  | true => [.ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]

 theorem no_label_call_exit (b : Bool) {out : List Admin} (h : LabelExit 0 [] (runningCode b) out) : False := by
  generalize he : runningCode b = code at h
  cases h with
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append] at he
    have hf := congrArg fnv he
    rw [fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    cases b <;> simp [runningCode, fnv, Admin.val?] at hf <;>
      obtain ⟨_, hec, _⟩ := hf <;> rw [← hec] at hc <;> exact hc
  | _ =>
    have hf := congrArg fnv he
    cases b <;> simp [runningCode, fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf

 theorem label_result_exit {r : NativeResult} {out : List Admin}
    (h : LabelExit 0 [] r.toCore.toAdmin out) : out = r.toCore.toAdmin := by
  generalize he : r.toCore.toAdmin = code at h
  cases h with
  | vals vs => rfl
  | trap => rfl
  | throw a => rfl
  | brZero hl hn =>
    have hf := congrArg fnv he
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin,
      fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf
  | brSucc hl =>
    have hf := congrArg fnv he
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin,
      fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf
  | ret =>
    have hf := congrArg fnv he
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin,
      fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append] at he
    have hf := congrArg fnv he
    rw [fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin,
      fnv_vals] at hf
    simp_all [Admin.IsReturnCallRef]

 theorem frame_result_exit_generic {H : Type} {s : Store H} {f : Frame} {r : NativeResult} {out : List Admin}
    (h : FrameExit s f 0 r.toCore.toAdmin out) : out = r.toCore.toAdmin ∧ CallerStart.VoidResult r := by
  generalize he : r.toCore.toAdmin = code at h
  cases h with
  | vals hn =>
    refine ⟨rfl, ?_⟩
    cases r with
    | trap =>
      have hf := congrArg fnv he
      simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, fnv_vals] at hf
    | values vs =>
      have hv := vals_inj.mp he
      have hl := congrArg List.length hv
      simp at hl
      have hz : vs = [] := List.length_eq_zero_iff.mp (by omega)
      subst vs
      trivial
  | trap =>
    refine ⟨rfl, ?_⟩
    cases r with
    | trap => trivial
    | values vs =>
      have hf := congrArg fnv he
      simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, fnv_vals, fnv, Admin.val?] at hf
  | throw a =>
    have hf := congrArg fnv he
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin,
      fnv_vals, fnv, Admin.val?] at hf
  | ret hn =>
    have hf := congrArg fnv he
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin,
      fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf
  | returnCallNull hc =>
    simp only [List.append_assoc, List.cons_append, List.nil_append] at he
    have hf := congrArg fnv he
    simp only [fnv_vals_append, fnv_ref_cons, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, fnv_vals] at hf
  | returnCallAddr hc hf he' hn =>
    simp only [List.append_assoc, List.cons_append, List.nil_append] at he
    have hh := congrArg fnv he
    simp only [fnv_vals_append, fnv_ref_cons, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hh
    cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, fnv_vals] at hh
theorem frame_result_exit {s : Store Unit} {f : Frame} {r : NativeResult} {out : List Admin}
    (h : FrameExit s f 0 r.toCore.toAdmin out) : out = r.toCore.toAdmin ∧ CallerStart.VoidResult r :=
  frame_result_exit_generic h
end Silmaril.Wasm.V1.SOS.CallerTransport.Proofs
