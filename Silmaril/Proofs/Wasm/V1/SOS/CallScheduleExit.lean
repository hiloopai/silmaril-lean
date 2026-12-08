module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det
variable {host : HostSemantics Bool}

theorem frame_step_iff (s : Store Bool) (r : NativeResult) (d : Config Bool) :
    Step .spec host (resultFrame s r) d ↔ CallerStart.VoidResult r ∧ d = done s r := by
  constructor
  · intro h
    rcases h.frame_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, hd⟩
    · exact False.elim (Step.result_stuck r.toCore hi)
    · obtain ⟨he, hv⟩ := CallerTransport.frame_result_exit_generic hx
      rw [he] at hd
      exact ⟨hv, hd⟩
  · rintro ⟨hv, rfl⟩
    cases r with
    | trap => exact .trapFrame
    | values vs => have hz : vs = [] := hv; subst vs; exact .frameVals (vs := []) rfl

theorem body_nil_step (p : Values) (s : Store Bool) :
    Step .spec host (body [] p s) (resultFrame s (.values p)) := by
  simpa [body, calls, wrap, resultFrame, Result.toAdmin, coreValues, CallSequence.coreValues, SequentialRaw.coreValues, Silmaril.Wasm.Execution.Runtime.Result.toCore] using
    (Step.ctxtFrame (Step.labelVals (s := s) (f := frame) (n := 0) (cont := []) (vs := coreValues p)) : Step .spec host _ _)

theorem body_nil_inv (p : Values) (s : Store Bool) {d : Config Bool}
    (h : Step .spec host (body [] p s) d) : d = resultFrame s (.values p) := by
  have hh : Step .spec host (wrap s (vals (coreValues p))) d := by simpa [body, calls] using h
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv hh
  rcases hs.label_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, he⟩
  · exact False.elim (Step.result_stuck (.values (coreValues p)) hi)
  · have hout := CallerTransport.label_result_exit (r := .values p) hx
    rw [hout] at he
    cases he
    exact hd

/-- Trap cleanup may remove a prefix or pending tail in pieces. No atomic-cleanup assumption. -/
theorem trap_code_inv {s : Store Bool} {f : Frame} (w : List Val) (tail : List Admin) {d : Config Bool}
    (h : Step .spec host ⟨s, f, vals w ++ .trap :: tail⟩ d) :
    ∃ u rest, d = ⟨s, f, vals u ++ .trap :: rest⟩ := by
  obtain ⟨sd, fd, code⟩ := d
  rcases Sim.Step.split_head (vs := w) (a := .trap) (es := tail) rfl h with
    ⟨ws, us, is, hv, hi, he⟩ | ⟨_, rfl, rfl, ws, us, r, r', hv, hr, hn, he⟩ | ⟨he, _⟩
  · obtain ⟨u, hu, _⟩ := Step.trap_vals_inv hi
    cases hu
    exact ⟨ws ++ u, tail, by simpa [vals, List.map_append, List.append_assoc] using he⟩
  · cases he
    exact ⟨ws, r', by simp only [List.append_assoc, List.singleton_append]⟩
  · cases he

theorem trap_exit (w : List Val) (tail : List Admin) {out : List Admin}
    (h : LabelExit 0 [] (vals w ++ .trap :: tail) out) : out = [.trap] := by
  generalize he : vals w ++ .trap :: tail = code at h
  cases h with
  | trap => rfl
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append] at he
    have hf := congrArg fnv he
    rw [fnv_vals_append, fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    simp [fnv, Admin.val?] at hf
    obtain ⟨_, hec, _⟩ := hf
    rw [← hec] at hc
    exact False.elim hc
  | _ =>
    have hf := congrArg fnv he
    simp [fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf

theorem trapped_inv (w : List Val) (tail : List Admin) (s : Store Bool) {d : Config Bool}
    (h : Step .spec host (trapped w tail s) d) :
    (∃ u rest, d = trapped u rest s) ∨ d = resultFrame s .trap := by
  obtain ⟨s', f', code, hi, hd⟩ := Termination.frame_label_inv h
  rcases hi.label_inv with ⟨_, _, _, hs, he⟩ | ⟨out, hx, he⟩
  · obtain ⟨u, rest, hu⟩ := trap_code_inv w tail hs
    cases hu
    cases he
    exact .inl ⟨u, rest, hd⟩
  · rw [trap_exit w tail hx] at he
    cases he
    exact .inr hd

theorem trapped_to_frame (w : List Val) (tail : List Admin) (s : Store Bool) :
    Steps .spec host (trapped w tail s) (resultFrame s .trap) := by
  have hclear : Steps .spec host (trapped w tail s) (trapped [] [] s) := by
    by_cases h : w = [] ∧ tail = []
    · obtain ⟨rfl, rfl⟩ := h; exact .refl
    · apply Relation.ReflTransGen.single
      apply Step.ctxtFrame
      apply Step.ctxtLabel
      have hn : w ≠ [] ∨ tail ≠ [] := by
        by_cases hw : w = []
        · exact .inr (fun ht => h ⟨hw, ht⟩)
        · exact .inl hw
      simpa only [vals, List.map_nil, List.nil_append, List.append_assoc, List.singleton_append] using
        (Step.trapInstrs (s := s) (f := frame) (vs := w) (rest := tail) hn : Step .spec host _ _)
  exact hclear.trans (Relation.ReflTransGen.single (.ctxtFrame .trapLabel))
end Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
