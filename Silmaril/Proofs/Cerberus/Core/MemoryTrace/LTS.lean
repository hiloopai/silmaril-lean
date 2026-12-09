module

public import Silmaril.Cerberus.Core.MemoryTrace.Defs

@[expose] public section
namespace Silmaril.Cerberus.Core.MemoryTrace

open Dynamics Interleave

variable {file : Program} {labels : Labels}

theorem Step.forget {wc : Bool} {s t : State} {e : Option String} (h : Step file labels wc s e t) :
    LocalStep file labels wc s t := by
  cases h with
  | next hr hp => exact .next hr hp
  | choose hr hp => exact .choose hr hp
  | update hr => exact .update hr
  | memory hr => exact .memory hr

theorem Local.forgetProof {wc : Bool} {s t : State} {es : List String} (h : Local file labels wc s es t) :
    LocalReaches file labels wc s t := by
  induction h with
  | refl => exact .refl
  | head step _ ih => exact .head step.forget ih

theorem Step.sound {s t : State} {es : Option String} (h : Step file labels false s es t) :
    ∃ label, (lts file labels).Tr s label t ∧ event label = es.toList := by
  cases h with
  | next hr hc =>
    refine ⟨.tau, Dynamics.Step.respond (live_of_requestAux file labels hr (fun _ h => nomatch h)) ?_, rfl⟩
    rw [request_of_requestAux file labels hr (fun s vs env k' h => hc.2 s vs env (by cases h; rfl))]
    exact Respond.next
  | choose hr _ =>
    refine ⟨.tau, Dynamics.Step.respond (live_of_requestAux file labels hr (fun _ h => nomatch h)) ?_, rfl⟩
    rw [request_of_requestAux file labels hr (fun _ _ _ _ h => nomatch h)]
    exact Respond.choose (by simp)
  | memory hr =>
    refine ⟨.memory _, Dynamics.Step.respond (live_of_requestAux file labels hr (fun _ h => nomatch h)) ?_, rfl⟩
    rw [request_of_requestAux file labels hr (fun _ _ _ _ h => nomatch h)]
    exact Respond.memory
  | update hr =>
    refine ⟨.tau, Dynamics.Step.respond (live_of_requestAux file labels hr (fun _ h => nomatch h)) ?_, rfl⟩
    rw [request_of_requestAux file labels hr (fun _ _ _ _ h => nomatch h)]
    exact Respond.update

theorem Local.soundProof {s t : State} {es : List String} (h : Local file labels false s es t) :
    Run file labels s es t := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | head step _ ih =>
    obtain ⟨l, tr, obs⟩ := step.sound
    obtain ⟨ls, trace, out⟩ := ih
    exact ⟨l :: ls, .stepL tr trace, by simp [events, obs, ← out]⟩

theorem Run.transProof {s t u : State} {a b : List String}
    (h : Run file labels s a t) (h' : Run file labels t b u) : Run file labels s (a ++ b) u := by
  obtain ⟨l, tr, gl⟩ := h
  obtain ⟨l', tr', gr⟩ := h'
  exact ⟨l ++ l', tr.comp _ tr', by simp [events, ← gl, ← gr]⟩

theorem Run.reachesProof {s t : State} {a : List String}
    (h : Run file labels s a t) : Interleave.CoreReaches file labels s t := by
  obtain ⟨l, trace, eq⟩ := h
  clear eq
  induction trace with
  | refl => exact .refl
  | stepL tr _ ih => exact .head ⟨_, tr⟩ ih

theorem Run.isolateProof {s t : State} {name : String} (h : Run file labels s [name] t) :
    ∃ before after, Run file labels s [] before ∧
      (lts file labels).Tr before (.memory name) after ∧ Run file labels after [] t := by
  obtain ⟨ls, trace, grade⟩ := h
  induction trace with
  | refl => simp [events] at grade
  | @stepL s l u ls t first rest ih =>
    cases l with
    | memory actual =>
      simp only [events, List.flatMap_cons, event, List.singleton_append, List.cons.injEq] at grade
      obtain ⟨eq, zero⟩ := grade
      subst actual
      exact ⟨s, u, ⟨[], .refl, rfl⟩, first, ⟨ls, rest, zero⟩⟩
    | tau | terminal _ =>
      have tail : events ls = [name] := by simpa [events, event] using grade
      obtain ⟨before, after, ⟨pre, path, eq⟩, action, suffix⟩ := ih tail
      exact ⟨before, after, ⟨_ :: pre, .stepL first path, by simpa [events, event] using eq⟩, action, suffix⟩

end Silmaril.Cerberus.Core.MemoryTrace
