module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit}

theorem call_continuation_step (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) :
    Step .spec host (wrap s (vals p ++ call :: tail)) (wrap s (vals p ++ (invoke ++ tail))) := by
  have hb : Step .spec host ⟨s, frame, [call]⟩ ⟨s, frame, invoke⟩ :=
    .call (a := 0) (fi := HostTransport.hostFunction) rfl hf
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) p))

/-- One real call composes with ANY instruction continuation, preserving value order and post-store. -/
theorem continuation_values (s t : Store Unit) (p q : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction)
    (hh : host () s [] (.returned t (.values (coreValues q)))) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call :: tail))
      (wrap t (vals (coreValues (p ++ q)) ++ tail)) := by
  refine Relation.ReflTransGen.head (call_continuation_step s (coreValues p) tail hf) ?_
  have he := SequentialRaw.host_continuation_return s t (coreValues p) tail (.values (coreValues q)) hf hh
  simpa [coreValues, SequentialRaw.coreValues, Result.toAdmin, vals, List.map_append, List.append_assoc] using
    Relation.ReflTransGen.single he

theorem continuation_trap (s t : Store Unit) (p : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction)
    (hh : host () s [] (.returned t .trap)) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call :: tail)) (trapped (coreValues p) tail t) :=
  Relation.ReflTransGen.head (call_continuation_step s (coreValues p) tail hf)
    (Relation.ReflTransGen.single (SequentialRaw.host_continuation_return s t (coreValues p) tail .trap hf hh))

theorem segment_remaining_le {R : Replies} {a b : Nat} {p q : Values} {s t : Store Unit}
    (h : Segment R a p s b q t) : b ≤ a := by
  induction h with
  | initial => exact Nat.le_refl _
  | values _ _ ih => omega

theorem segment_mono {R S : Replies} (hRS : ∀ s r t, R s r t → S s r t)
    {a b : Nat} {p q : Values} {s t : Store Unit} (h : Segment R a p s b q t) : Segment S a p s b q t := by
  induction h with
  | initial => exact .initial
  | values _ reply ih => exact .values ih (hRS _ _ _ reply)

theorem segment_trans {R : Replies} {a b c : Nat} {p q r : Values} {s t u : Store Unit}
    (h₁ : Segment R a p s b q t) (h₂ : Segment R b q t c r u) : Segment R a p s c r u := by
  induction h₂ with
  | initial => exact h₁
  | values _ reply ih => exact .values ih reply

theorem segment_continuation {R : Replies} {n a b : Nat} {p q : Values} {s t : Store Unit}
    (ha : Adequate host R n) (hl : Lookup R n) (history : History R n a p s)
    (segment : Segment R a p s b q t) : Steps .spec host (body a p s) (body b q t) := by
  induction segment with
  | initial => exact .refl
  | @values k p q s t prior reply ih =>
    have hp := segment_trans history prior
    have hc := continuation_values s t p q (calls k) (hl _ _ _ hp)
      ((ha _ _ _ hp _ _).mpr ⟨.values q, reply, rfl⟩)
    exact ih.trans (by simpa [body, calls, List.replicate_succ] using hc)

theorem lookup_of_after {R : Replies} {n : Nat} (h : LookupAfter R n) : Lookup R n := by
  intro k p s hh
  generalize he : k + 1 = j at hh
  induction hh with
  | initial => rfl
  | @values j p q s t prior reply ih =>
    exact h _ _ _ _ _ prior reply (by omega)

theorem history_reached {R : Replies} {n k : Nat} {p : Values} {s : Store Unit}
    (ha : Adequate host R n) (hl : Lookup R n) (hh : History R n k p s) :
    Steps .spec host (body n [] (store n)) (body k p s) :=
  segment_continuation ha hl .initial hh

theorem body_call_inv (k : Nat) (p : Values) (s : Store Unit)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) {d : Config Unit}
    (h : Step .spec host (body (k + 1) p s) d) : d = parked k p s := by
  exact SequentialRaw.call_continuation_inv s (coreValues p) (calls k) hf h

theorem parked_step_iff {R : Replies} {n : Nat} (ha : Adequate host R n) (hl : Lookup R n)
    (k : Nat) (p : Values) (s : Store Unit) (hp : History R n (k + 1) p s) (d : Config Unit) :
    Step .spec host (parked k p s) d ↔
      (∃ q t, R s (.values q) t ∧ d = body k (p ++ q) t) ∨
      (∃ t, R s .trap t ∧ d = trapped (coreValues p) (calls k) t) ∨
      (host () s [] .diverged ∧ d = parked k p s) := by
  constructor
  · intro h
    rcases SequentialRaw.host_continuation_inv s (coreValues p) (calls k) (hl _ _ _ hp) h with
      ⟨t, r, hh, hd⟩ | ⟨hh, hd⟩
    · obtain ⟨q, hq, rfl⟩ := (ha _ _ _ hp _ _).mp hh
      cases q with
      | values q =>
        exact .inl ⟨q, t, hq, by simpa [body, coreValues, SequentialRaw.coreValues,
          Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, vals, List.map_append, List.append_assoc] using hd⟩
      | trap => exact .inr (.inl ⟨t, hq, hd⟩)
    · exact .inr (.inr ⟨hh, hd⟩)
  · rintro (⟨q, t, hq, rfl⟩ | ⟨t, hq, rfl⟩ | ⟨hh, rfl⟩)
    · have he := SequentialRaw.host_continuation_return s t (coreValues p) (calls k)
        (.values (coreValues q)) (hl _ _ _ hp) ((ha _ _ _ hp _ _).mpr ⟨.values q, hq, rfl⟩)
      simpa [parked, body, coreValues, SequentialRaw.coreValues, Result.toAdmin, vals,
        List.map_append, List.append_assoc] using he
    · exact SequentialRaw.host_continuation_return s t (coreValues p) (calls k) .trap
        (hl _ _ _ hp) ((ha _ _ _ hp _ _).mpr ⟨.trap, hq, rfl⟩)
    · exact SequentialRaw.host_continuation_div s (coreValues p) (calls k) (hl _ _ _ hp) hh
end Silmaril.Wasm.V1.SOS.CallSequence.Proofs
