module

public import Silmaril.Wasm.Execution.Core.Inversion.Defs
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.Core.Sim.Segments

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Inversion.Exits

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s : Store H} {f F : Frame} {n : Nat} {cont : Expr} {b out : List Admin}

theorem label_step (h : LabelExit n cont b out) :
    Step P host ⟨s, f, [.label n cont b]⟩ ⟨s, f, out⟩ := by
  cases h with
  | vals => exact .labelVals
  | brZero hz hn => exact .brLabelZero hz hn
  | brSucc hp => exact .brLabelSucc hp
  | ret => exact .returnLabel
  | returnCall hc => exact .returnCallRefLabel hc
  | throw => exact .throwRefLabel
  | trap => exact .trapLabel

theorem label_stuck_out (h : LabelExit n [] b out) (c : Config H) :
    ¬ Step P host ⟨s, f, out⟩ c := by
  cases h with
  | vals => exact Step.not_vals
  | brZero => simp only [expression, List.map_nil, List.append_nil]; exact Step.not_vals
  | brSucc => exact Step.br_vals_stuck
  | ret => exact Step.return_vals_stuck
  | @returnCall vs cr _ hc =>
    have exit := LabelExit.returnCall (n := n) (cont := []) (vs := vs) (rest := []) hc
    simp only [List.append_nil] at exit
    exact Abstract.labelExit_stuck exit c
  | throw => exact Step.throwing_stuck
  | trap => exact Step.trap_stuck

theorem label_result (r : Result) : LabelExit n cont r.toAdmin r.toAdmin := by
  cases r <;> constructor

private theorem result_mem {r : Result} {a : Admin} (hm : a ∈ r.toAdmin) :
    a.val?.isSome ∨ a = .trap ∨ a = .plain .throwRef := by
  cases r with
  | values vs =>
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
    simp
  | throw addr =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl rfl
    · exact .inr (.inr (List.mem_singleton.mp hm))
  | trap => exact .inr (.inl (List.mem_singleton.mp hm))

private theorem not_tail {r : Result} {cr : Admin} (hc : cr.IsReturnCallRef) :
    cr ∉ r.toAdmin := by
  intro hm
  have h := result_mem hm
  rcases Admin.isReturnCallRef_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Admin.val?] at h

theorem label_of_result {r : Result} (h : LabelExit n cont r.toAdmin out) :
    out = r.toAdmin := by
  generalize eq : r.toAdmin = b at h ⊢
  cases h with
  | vals | throw | trap => rfl
  | @brZero _ _ l | @brSucc _ l =>
    have hz := result_mem (r := r) (a := .plain (.br l)) (by rw [eq]; simp)
    simp [Admin.val?] at hz
  | ret =>
    have hz := result_mem (r := r) (a := .plain .return_) (by rw [eq]; simp)
    simp [Admin.val?] at hz
  | returnCall hc => exact (not_tail (r := r) hc (by rw [eq]; simp)).elim

theorem frame_of_result {r : Result} (h : FrameExit s F n r.toAdmin out) :
    out = r.toAdmin ∧ (∀ vs, r = .values vs → vs.length = n) := by
  generalize eq : r.toAdmin = b at h ⊢
  cases h with
  | vals hn =>
    refine ⟨rfl, ?_⟩
    rintro vs rfl
    simpa [Result.toAdmin, hn] using congrArg List.length eq
  | ret =>
    have hz := result_mem (r := r) (a := .plain .return_) (by rw [eq]; simp)
    simp [Admin.val?] at hz
  | throw | trap =>
    refine ⟨rfl, ?_⟩
    rintro vs rfl
    have hz := congrArg (List.all · Admin.isVal) eq
    simp [Result.toAdmin, throwing, Admin.isVal, Admin.val?] at hz
  | returnCallAddr hc | returnCallNull hc =>
    exact (not_tail (r := r) hc (by rw [eq]; simp)).elim

theorem frame_result (r : Result) (arity : ∀ vs, r = .values vs → vs.length = n) :
    FrameExit s F n r.toAdmin r.toAdmin := by
  cases r with
  | values vs => exact .vals (arity vs rfl)
  | trap => exact .trap
  | throw a => exact .throw a

theorem frame_step {s : Store H} {f F : Frame} {n : Nat} {b out : List Admin}
    (h : FrameExit s F n b out) : Step P host ⟨s, f, [.frame n F b]⟩ ⟨s, f, out⟩ := by
  cases h with
  | vals hn => exact .frameVals hn
  | ret hn => exact .returnFrame hn
  | trap => exact .trapFrame
  | throw => exact .throwRefFrame
  | returnCallNull hc => exact .returnCallRefFrameNull hc
  | returnCallAddr hc hf he hn => exact .returnCallRefFrameAddr hc hf he hn

end Silmaril.Proofs.Wasm.Execution.Core.Inversion.Exits
