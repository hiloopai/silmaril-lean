module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Bool}

theorem module_lookup (b : Bool) : frame.module.funcs[(index b).toNat]? = some (slot b) := by
  cases b <;> rfl

theorem call_continuation_step (b : Bool) (s : Store Bool) (p : List Val) (tail : List Admin)
    (hf : s.funcs[slot b]? = some (hostFunction b)) :
    Step .spec host (wrap s (vals p ++ call b :: tail)) (wrap s (vals p ++ (invoke b ++ tail))) := by
  have hb : Step .spec host ⟨s, frame, [call b]⟩ ⟨s, frame, invoke b⟩ :=
    .call (module_lookup b) hf
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) p))

theorem continuation_values (b : Bool) (s t : Store Bool) (p q : Values) (tail : List Admin)
    (hf : s.funcs[slot b]? = some (hostFunction b))
    (hh : host b s [] (.returned t (.values (coreValues q)))) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call b :: tail))
      (wrap t (vals (coreValues (p ++ q)) ++ tail)) := by
  refine Relation.ReflTransGen.head (call_continuation_step b s (coreValues p) tail hf) ?_
  have he := SequentialRaw.generic_host_return s t frame (coreValues p) tail (slot b) b (.values (coreValues q)) hf hh
  simpa [wrap, invoke, coreValues, CallSequence.coreValues, SequentialRaw.coreValues, Result.toAdmin, vals, List.map_append, List.append_assoc] using
    Relation.ReflTransGen.single he

theorem continuation_trap (b : Bool) (s t : Store Bool) (p : Values) (tail : List Admin)
    (hf : s.funcs[slot b]? = some (hostFunction b)) (hh : host b s [] (.returned t .trap)) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call b :: tail)) (trapped (coreValues p) tail t) :=
  Relation.ReflTransGen.head (call_continuation_step b s (coreValues p) tail hf)
    (Relation.ReflTransGen.single (SequentialRaw.generic_host_return s t frame (coreValues p) tail (slot b) b .trap hf hh))

theorem segment_trans {R : Replies} {a b c : List Bool} {p q r : Values} {s t u : Store Bool}
    (h₁ : Segment R a p s b q t) (h₂ : Segment R b q t c r u) : Segment R a p s c r u := by
  induction h₂ with
  | initial => exact h₁
  | values _ reply ih => exact .values ih reply

theorem segment_suffix {R : Replies} {a b : List Bool} {p q : Values} {s t : Store Bool}
    (h : Segment R a p s b q t) : b.IsSuffix a := by
  induction h with
  | initial => exact ⟨[], rfl⟩
  | @values head rest p q s t prior reply ih =>
    obtain ⟨xs, hx⟩ := ih
    exact ⟨xs ++ [head], by simpa only [List.append_assoc, List.singleton_append] using hx⟩

theorem segment_continuation {R : Replies} {schedule a b : List Bool} {p q : Values} {s t : Store Bool}
    (ha : Adequate host R schedule) (hl : Lookup R schedule) (history : History R schedule a p s)
    (segment : Segment R a p s b q t) : Steps .spec host (body a p s) (body b q t) := by
  induction segment with
  | initial => exact .refl
  | @values b rest p q s t prior reply ih =>
    have hp := segment_trans history prior
    have hc := continuation_values b s t p q (calls rest) (hl _ _ _ _ hp)
      ((ha _ _ _ _ hp _ _).mpr ⟨.values q, reply, rfl⟩)
    exact ih.trans (by simpa [body, calls, List.map_cons] using hc)

theorem lookup_of_after {R : Replies} {schedule : List Bool} (h : LookupAfter R schedule) : Lookup R schedule := by
  intro b rest p s hh
  generalize he : b :: rest = remaining at hh
  induction hh with
  | initial => cases b <;> rfl
  | @values prev rem p q s t prior reply ih =>
    cases he
    exact h _ _ _ _ _ _ _ prior reply

theorem history_reached {R : Replies} {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (ha : Adequate host R schedule) (hl : Lookup R schedule) (hh : History R schedule remaining p s) :
    Steps .spec host (body schedule [] (store schedule)) (body remaining p s) :=
  segment_continuation ha hl .initial hh

theorem body_call_inv (b : Bool) (remaining : List Bool) (p : Values) (s : Store Bool)
    (hf : s.funcs[slot b]? = some (hostFunction b)) {d : Config Bool}
    (h : Step .spec host (body (b :: remaining) p s) d) : d = parked b remaining p s :=
  SequentialRaw.generic_call_inv s frame (coreValues p) (calls remaining) (index b) (slot b) b (module_lookup b) hf h

theorem parked_step_iff {R : Replies} {schedule : List Bool} (ha : Adequate host R schedule) (hl : Lookup R schedule)
    (b : Bool) (remaining : List Bool) (p : Values) (s : Store Bool) (hp : History R schedule (b :: remaining) p s) (d : Config Bool) :
    Step .spec host (parked b remaining p s) d ↔
      (∃ q t, R b s (.values q) t ∧ d = body remaining (p ++ q) t) ∨
      (∃ t, R b s .trap t ∧ d = trapped (coreValues p) (calls remaining) t) ∨
      (host b s [] .diverged ∧ d = parked b remaining p s) := by
  constructor
  · intro h
    rcases SequentialRaw.generic_host_inv s frame (coreValues p) (calls remaining) (slot b) b (hl _ _ _ _ hp) h with
      ⟨t, r, hh, hd⟩ | ⟨hh, hd⟩
    · obtain ⟨q, hq, rfl⟩ := (ha _ _ _ _ hp _ _).mp hh
      cases q with
      | values q => exact .inl ⟨q, t, hq, by simpa [body, wrap, coreValues, CallSequence.coreValues, SequentialRaw.coreValues,
          Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, vals, List.map_append, List.append_assoc] using hd⟩
      | trap => exact .inr (.inl ⟨t, hq, hd⟩)
    · exact .inr (.inr ⟨hh, hd⟩)
  · rintro (⟨q, t, hq, rfl⟩ | ⟨t, hq, rfl⟩ | ⟨hh, rfl⟩)
    · have he := SequentialRaw.generic_host_return s t frame (coreValues p) (calls remaining) (slot b) b
        (.values (coreValues q)) (hl _ _ _ _ hp) ((ha _ _ _ _ hp _ _).mpr ⟨.values q, hq, rfl⟩)
      simpa [parked, body, wrap, invoke, coreValues, CallSequence.coreValues, SequentialRaw.coreValues, Result.toAdmin, vals,
        List.map_append, List.append_assoc] using he
    · exact SequentialRaw.generic_host_return s t frame (coreValues p) (calls remaining) (slot b) b .trap
        (hl _ _ _ _ hp) ((ha _ _ _ _ hp _ _).mpr ⟨.trap, hq, rfl⟩)
    · exact SequentialRaw.generic_host_div s frame (coreValues p) (calls remaining) (slot b) b (hl _ _ _ _ hp) hh
end Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
