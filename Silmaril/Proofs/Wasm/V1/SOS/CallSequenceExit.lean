module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det
variable {host : HostSemantics Unit}

theorem trap_code_descent {s : Store Unit} {f : Frame} (w : List Val) (tail : List Admin) {d : Config Unit}
    (h : Step .spec host ⟨s, f, vals w ++ .trap :: tail⟩ d) :
    ∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = ⟨s, f, vals u ++ .trap :: rest⟩ := by
  obtain ⟨sd, fd, code⟩ := d
  rcases Sim.Step.split_head (vs := w) (a := .trap) (es := tail) rfl h with
    ⟨ws, us, is, hv, hi, he⟩ | ⟨_, rfl, rfl, ws, us, r, r', hv, hr, hn, he⟩ | ⟨he, _⟩
  · obtain ⟨u, hu, hn⟩ := Step.trap_vals_inv hi
    cases hu
    refine ⟨ws ++ u, tail, ?_, ?_⟩
    · have hw := congrArg List.length hv
      simp only [List.length_append] at hw ⊢
      omega
    · simpa [vals, List.map_append, List.append_assoc] using he
  · cases he
    refine ⟨ws, r', ?_, by simp only [List.append_assoc, List.singleton_append]⟩
    have hw := congrArg List.length hv
    have ht := congrArg List.length hr
    simp only [List.length_append] at hw ht
    rcases hn with hn | hn
    · have hh : us.length ≠ 0 := fun h0 => hn (List.length_eq_zero_iff.mp h0)
      omega
    · have hh : r.length ≠ 0 := fun h0 => hn (List.length_eq_zero_iff.mp h0)
      omega
  · cases he

theorem trap_code_inv {s : Store Unit} {f : Frame} (w : List Val) (tail : List Admin) {d : Config Unit}
    (h : Step .spec host ⟨s, f, vals w ++ .trap :: tail⟩ d) :
    ∃ u rest, d = ⟨s, f, vals u ++ .trap :: rest⟩ := by
  obtain ⟨u, rest, _, he⟩ := trap_code_descent w tail h
  exact ⟨u, rest, he⟩

theorem trap_exit (w : List Val) (tail : List Admin) {out : List Admin}
    (h : LabelExit 0 [] (vals w ++ .trap :: tail) out) : w = [] ∧ tail = [] ∧ out = [.trap] := by
  generalize he : vals w ++ .trap :: tail = code at h
  cases h with
  | trap =>
    have hl := congrArg List.length he
    simp only [List.length_append, vals, List.length_map, List.length_cons, List.length_nil] at hl
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    have ht : tail = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨hw, ht, rfl⟩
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

theorem trapped_descent (w : List Val) (tail : List Admin) (t : Store Unit) {d : Config Unit}
    (h : Step .spec host (trapped w tail t) d) :
    (∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = trapped u rest t) ∨
      (w = [] ∧ tail = [] ∧ d = resultFrame t .trap) := by
  obtain ⟨s', f', code, hi, hd⟩ := Termination.frame_label_inv h
  rcases hi.label_inv with ⟨s, f, b, hs, he⟩ | ⟨out, hx, he⟩
  · obtain ⟨u, rest, hn, hu⟩ := trap_code_descent w tail hs
    cases hu
    cases he
    exact .inl ⟨u, rest, hn, hd⟩
  · obtain ⟨hw, ht, rfl⟩ := trap_exit w tail hx
    cases he
    exact .inr ⟨hw, ht, hd⟩

theorem trapped_inv (w : List Val) (tail : List Admin) (t : Store Unit) {d : Config Unit}
    (h : Step .spec host (trapped w tail t) d) :
    (∃ u rest, d = trapped u rest t) ∨ (w = [] ∧ tail = [] ∧ d = resultFrame t .trap) := by
  rcases trapped_descent w tail t h with ⟨u, rest, _, he⟩ | he
  · exact .inl ⟨u, rest, he⟩
  · exact .inr he

theorem trapped_to_frame (w : List Val) (tail : List Admin) (t : Store Unit) :
    Steps .spec host (trapped w tail t) (resultFrame t .trap) := by
  have hclear : Steps .spec host (trapped w tail t) (trapped [] [] t) := by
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
        (Step.trapInstrs (s := t) (f := frame) (vs := w) (rest := tail) hn : Step .spec host _ _)
  exact hclear.trans (Relation.ReflTransGen.single (.ctxtFrame .trapLabel))

theorem trapped_cleanup (w : List Val) (tail : List Admin) (t : Store Unit) :
    Steps .spec host (trapped w tail t) (done t .trap) :=
  (trapped_to_frame w tail t).trans (Relation.ReflTransGen.single
    (CallerPolicy.frame_step_iff t .trap _ |>.mpr ⟨trivial, rfl⟩))
end Silmaril.Wasm.V1.SOS.CallSequence.Proofs
