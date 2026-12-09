module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleAdmission
import Silmaril.Proofs.Wasm.V1.SOS.CallSchedule
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Bool} {R : Replies} {schedule : List Bool}

theorem translated_calls (schedule : List Bool) :
    V1.Expr.toCore (schedule.map (fun b => .call (index b))) = schedule.map (fun b => Wasm.Instr.call (index b)) := by
  induction schedule with
  | nil => rfl
  | cons b rest ih => exact congrArg (List.cons (Wasm.Instr.call (index b))) ih

theorem function_code (schedule : List Bool) :
    (function schedule).toCore = ⟨⟨0⟩, [], schedule.map (fun b => .call (index b))⟩ := by
  simp [function, V1.Func.toCore, translated_calls]

theorem start_step (schedule : List Bool) (host : HostSemantics Bool) : Step .spec host (entry schedule) (invocation schedule) :=
  .call (a := 2) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ moduleInstance (function schedule).toLime)) rfl rfl

theorem start_inv (schedule : List Bool) {d : Config Bool} (h : Step .spec host (entry schedule) d) : d = invocation schedule :=
  h.call_inv_of (a := 2) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ moduleInstance (function schedule).toLime)) rfl rfl

theorem invoke_step (schedule : List Bool) (host : HostSemantics Bool) :
    Step .spec host (invocation schedule) (body schedule [] (store schedule)) := by
  have hh := Step.callRefFunc (host := host) (P := Numerics.Profile.spec) (vs := []) (ps := .nil) (rs := .nil)
    (s := store schedule) (f := frame) (a := 2) (c := .callRefType (V1.FuncType.toDefType ⟨[], []⟩))
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ moduleInstance (function schedule).toLime))
    (code := (function schedule).toLime.toCore) (by trivial) rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
  convert hh using 1 <;>
    simp [function_code, body, calls, expression, List.map_map, Function.comp_def, CallSchedule.call,
      coreValues, CallSequence.coreValues, SequentialRaw.coreValues, vals, wrap,
      Silmaril.Wasm.Execution.Runtime.FuncInst.toCore, Frame.forCall, frame,
      invocation, Validation.Ty.length]

theorem invoke_inv (schedule : List Bool) {d : Config Bool} (h : Step .spec host (invocation schedule) d) :
    d = body schedule [] (store schedule) := by
  have hh := h.callRef_wasm_inv_exact (vs := []) (a := 2)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ moduleInstance (function schedule).toLime))
    (code := (function schedule).toLime.toCore) (by trivial) rfl rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl
  convert hh using 1;
    simp [function_code, body, calls, expression, List.map_map, Function.comp_def, CallSchedule.call,
      coreValues, CallSequence.coreValues, SequentialRaw.coreValues, vals, wrap,
      Silmaril.Wasm.Execution.Runtime.FuncInst.toCore, Frame.forCall, frame,
      Validation.Ty.length]

theorem entry_prefix (schedule : List Bool) (host : HostSemantics Bool) :
    Steps .spec host (entry schedule) (body schedule [] (store schedule)) :=
  Relation.ReflTransGen.head (start_step schedule host) (Relation.ReflTransGen.single (invoke_step schedule host))

theorem entry_steps_iff (schedule : List Bool) (d : Config Bool) : Steps .spec host (entry schedule) d ↔
    d = entry schedule ∨ d = invocation schedule ∨ Steps .spec host (body schedule [] (store schedule)) d := by
  constructor
  · intro hs
    rcases hs.cases_head with rfl | ⟨e, he, hd⟩
    · exact .inl rfl
    · rw [start_inv schedule he] at hd
      rcases hd.cases_head with rfl | ⟨e, he, hd⟩
      · exact .inr (.inl rfl)
      · rw [invoke_inv schedule he] at hd
        exact .inr (.inr hd)
  · rintro (rfl | rfl | hs)
    · exact .refl
    · exact Relation.ReflTransGen.single (start_step schedule host)
    · exact (entry_prefix schedule host).trans hs

theorem entry_not_result (schedule : List Bool) (res : Result) : (entry schedule).code ≠ res.toAdmin := by
  intro hc
  have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
  cases res <;> simp [entry, Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
    Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

theorem invocation_not_result (schedule : List Bool) (res : Result) : (invocation schedule).code ≠ res.toAdmin := by
  intro hc
  have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
  cases res <;> simp [invocation, Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
    Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

theorem finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (d : Config Bool) (res : Result) :
    Entry.Finishes .spec host (entry schedule) d res ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases (entry_steps_iff schedule d).mp hs with rfl | rfl | hs
    · exact False.elim (entry_not_result schedule res hc)
    · exact False.elim (invocation_not_result schedule res hc)
    · exact (body_finishes_iff ha hl d res).mp ⟨hs, hc⟩
  · intro h
    obtain ⟨hs, hc⟩ := (body_finishes_iff ha hl d res).mpr h
    exact ⟨(entry_prefix schedule host).trans hs, hc⟩

theorem instantiated_finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) {c : Config Bool}
    (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c)
    (d : Config Bool) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  rw [instantiate_inv schedule hc]
  exact finishes_iff ha hl d res

theorem projected_finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) {X : Type}
    (project : Store Bool → X) {c : Config Bool}
    (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c)
    (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ res = r.toCore ∧ project t = x := by
  constructor
  · rintro ⟨d, hf, hx⟩
    obtain ⟨t, r, hr, hv, rfl, he⟩ := (instantiated_finishes_iff ha hl hc d res).mp hf
    exact ⟨t, r, hr, hv, he, hx⟩
  · rintro ⟨t, r, hr, hv, rfl, hx⟩
    exact ⟨done t r, (instantiated_finishes_iff ha hl hc _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩, hx⟩
end Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
