module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceAdmission
import Silmaril.Proofs.Wasm.V1.SOS.CallSequence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {R : Replies} {n : Nat}

theorem translated_calls (n : Nat) :
    V1.Expr.toCore (List.replicate n (.call ⟨0⟩)) = List.replicate n (.call ⟨0⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ]
    exact congrArg (List.cons (Wasm.Instr.call ⟨0⟩)) ih

theorem function_code (n : Nat) : (function n).toCore = ⟨⟨0⟩, [], List.replicate n (.call ⟨0⟩)⟩ := by
  simp [function, V1.Func.toCore, translated_calls]

theorem start_step (n : Nat) (host : HostSemantics Unit) : Step .spec host (entry n) (invocation n) :=
  .call (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) (function n).toLime)) rfl rfl

theorem start_inv (n : Nat) {d : Config Unit} (h : Step .spec host (entry n) d) : d = invocation n :=
  h.call_inv_of (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) (function n).toLime)) rfl rfl

theorem invoke_step (n : Nat) (host : HostSemantics Unit) : Step .spec host (invocation n) (body n [] (store n)) := by
  have hh := Step.callRefFunc (host := host) (P := Numerics.Profile.spec) (vs := []) (ps := .nil) (rs := .nil)
    (s := store n) (f := frame) (a := 1) (c := .callRefType (V1.FuncType.toDefType ⟨[], []⟩))
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) (function n).toLime))
    (code := (function n).toLime.toCore) (by trivial) rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
  simpa [function_code, body, calls, expression, List.map_replicate, call, SequentialRaw.call,
    SequentialStart.call, coreValues, SequentialRaw.coreValues, vals, wrap, SequentialRaw.wrap,
    SequentialStart.wrap, Silmaril.Wasm.Execution.Runtime.FuncInst.toCore, Frame.forCall,
    CallerTransport.frame, CallerStart.outer, Silmaril.Wasm.Execution.Runtime.Frame.toCore, invocation,
    Validation.Ty.length] using hh

theorem invoke_inv (n : Nat) {d : Config Unit} (h : Step .spec host (invocation n) d) : d = body n [] (store n) := by
  have hh := h.callRef_wasm_inv_exact (vs := []) (a := 1)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) (function n).toLime))
    (code := (function n).toLime.toCore) (by trivial) rfl rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl
  simpa [function_code, body, calls, expression, List.map_replicate, call, SequentialRaw.call,
    SequentialStart.call, coreValues, SequentialRaw.coreValues, vals, wrap, SequentialRaw.wrap,
    SequentialStart.wrap, Silmaril.Wasm.Execution.Runtime.FuncInst.toCore, Frame.forCall,
    CallerTransport.frame, CallerStart.outer, Silmaril.Wasm.Execution.Runtime.Frame.toCore,
    Validation.Ty.length] using hh

theorem entry_prefix (n : Nat) (host : HostSemantics Unit) :
    Steps .spec host (entry n) (body n [] (store n)) :=
  Relation.ReflTransGen.head (start_step n host) (Relation.ReflTransGen.single (invoke_step n host))

theorem entry_steps_iff (n : Nat) (d : Config Unit) : Steps .spec host (entry n) d ↔
    d = entry n ∨ d = invocation n ∨ Steps .spec host (body n [] (store n)) d := by
  constructor
  · intro hs
    rcases hs.cases_head with rfl | ⟨e, he, hd⟩
    · exact .inl rfl
    · rw [start_inv n he] at hd
      rcases hd.cases_head with rfl | ⟨e, he, hd⟩
      · exact .inr (.inl rfl)
      · rw [invoke_inv n he] at hd
        exact .inr (.inr hd)
  · rintro (rfl | rfl | hs)
    · exact .refl
    · exact Relation.ReflTransGen.single (start_step n host)
    · exact (entry_prefix n host).trans hs

theorem entry_not_result (n : Nat) (res : Result) : (entry n).code ≠ res.toAdmin := by
  intro hc
  have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
  cases res <;> simp [entry, Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
    Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

theorem invocation_not_result (n : Nat) (res : Result) : (invocation n).code ≠ res.toAdmin := by
  intro hc
  have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
  cases res <;> simp [invocation, Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
    Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

theorem finishes_iff (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (entry n) d res ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases (entry_steps_iff n d).mp hs with rfl | rfl | hs
    · exact False.elim (entry_not_result n res hc)
    · exact False.elim (invocation_not_result n res hc)
    · exact (body_finishes_iff ha hl d res).mp ⟨hs, hc⟩
  · intro h
    obtain ⟨hs, hc⟩ := (body_finishes_iff ha hl d res).mpr h
    exact ⟨(entry_prefix n host).trans hs, hc⟩

theorem instantiated_finishes_iff (ha : Adequate host R n) (hl : Lookup R n) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := by
  rw [instantiate_inv n hc]
  exact finishes_iff ha hl d res

theorem projected_finishes_iff (ha : Adequate host R n) (hl : Lookup R n) {X : Type}
    (project : Store Unit → X) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ res = r.toCore ∧ project t = x := by
  constructor
  · rintro ⟨d, hf, hx⟩
    obtain ⟨t, r, hr, hv, rfl, he⟩ := (instantiated_finishes_iff ha hl hc d res).mp hf
    exact ⟨t, r, hr, hv, he, hx⟩
  · rintro ⟨t, r, hr, hv, rfl, hx⟩
    exact ⟨done t r, (instantiated_finishes_iff ha hl hc _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩, hx⟩

end Silmaril.Wasm.V1.SOS.CallSequence.Proofs
