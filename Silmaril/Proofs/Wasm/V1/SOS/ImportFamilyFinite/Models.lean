module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Classification
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat}

theorem segment_length {S : Type} {R : Replies k S}
    (hq : ∀ i s q t, R i s (.values q) t → q.length = 1)
    {a remaining : List (Fin k)} {p q : Values} {s t : S} (h : Segment R a p s remaining q t) :
    q.length + remaining.length = p.length + a.length := by
  induction h with
  | initial => rfl
  | values _ hr ih =>
    have he := hq _ _ _ _ hr
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

theorem word_history_length {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (h : History (updatingReplies wordReply) hk schedule remaining p s) : p.length + remaining.length = schedule.length := by
  have hq : ∀ (i : Fin k) s q t, updatingReplies wordReply i s (.values q) t → q.length = 1 := by
    intro i s q t hr
    have he := Silmaril.Wasm.Execution.Runtime.Result.values.inj hr.1
    rw [he]
    rfl
  simpa only [List.length_nil, Nat.zero_add] using segment_length hq h

theorem word_outcome_values {hk : Bound k} {schedule : List (Fin k)} {t : Store (Fin k)} {r : NativeResult}
    (h : Outcome (updatingReplies wordReply) schedule (store hk schedule) t r) :
    ∃ p, r = .values p ∧ p.length = schedule.length := by
  cases h with
  | values hp => exact ⟨_, rfl, by simpa only [List.length_nil, Nat.add_zero] using word_history_length hp⟩
  | trap _ hr => cases hr.1

/-- Excludes EVERY finite finish, not merely the exhibited raw frame's exit. -/
theorem word_no_finish (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ [])
    {c : Config (Fin k)} (hi : Instantiate .spec (updatingHost wordReply) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) c d res := by
  intro hf
  obtain ⟨t, r, ho, hv, _, _⟩ := (admitted_finishes_iff (updating_adequate wordReply hk schedule) (updating_lookup wordReply hk schedule) hi d res).mp hf
  obtain ⟨p, rfl, he⟩ := word_outcome_values ho
  change p = [] at hv
  subst p
  exact hne (List.length_eq_zero_iff.mp he.symm)

theorem empty_segment_exact {S : Type} {R : Replies k S} (B : Fin k → S → S)
    (hr : ∀ i s q t, R i s (.values q) t → q = [] ∧ t = B i s)
    {a remaining : List (Fin k)} {p q : Values} {s t : S} (h : Segment R a p s remaining q t) :
    ∃ part, a = part ++ remaining ∧ q = p ∧ t = part.foldl (fun s i => B i s) s := by
  induction h with
  | initial => exact ⟨[], rfl, rfl, rfl⟩
  | @values i rest q vs u t prior reply ih =>
    obtain ⟨part, ha, rfl, ht⟩ := ih
    obtain ⟨rfl, rfl⟩ := hr _ _ _ _ reply
    refine ⟨part ++ [i], ?_, by simp, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using ha
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ← ht]

theorem empty_outcome_iff (hk : Bound k) (schedule : List (Fin k)) (t : Store (Fin k)) (r : NativeResult) :
    Outcome (updatingReplies emptyReply) schedule (store hk schedule) t r ↔
      t = schedule.foldl (fun s i => bump i s) (store hk schedule) ∧ r = .values [] := by
  constructor
  · intro h
    cases h with
    | values hp =>
      have hr : ∀ (i : Fin k) s q t, updatingReplies emptyReply i s (.values q) t → q = [] ∧ t = bump i s := by
        intro i s q t hh
        exact ⟨Silmaril.Wasm.Execution.Runtime.Result.values.inj hh.1, hh.2⟩
      obtain ⟨part, ha, rfl, ht⟩ := empty_segment_exact bump hr hp
      simp only [List.append_nil] at ha
      exact ⟨ha ▸ ht, rfl⟩
    | trap _ hr => cases hr.1
  · rintro ⟨rfl, rfl⟩
    exact .values (count_history hk schedule)

theorem empty_finishes_iff (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (updatingHost emptyReply) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec (updatingHost emptyReply) c d res ↔
      d = done (schedule.foldl (fun s i => bump i s) (store hk schedule)) (.values []) ∧ res = .values [] := by
  rw [admitted_finishes_iff (updating_adequate emptyReply hk schedule) (updating_lookup emptyReply hk schedule) hi]
  constructor
  · rintro ⟨t, r, ho, _, hd, he⟩
    obtain ⟨rfl, rfl⟩ := (empty_outcome_iff hk schedule t r).mp ho
    exact ⟨hd, he⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, .values [], .values (count_history hk schedule), rfl, rfl, rfl⟩

theorem absent_adequate (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (absentHost k) (absentReplies k) hk schedule := by
  intro i remaining p s hp t r
  simp [absentHost, absentReplies]

theorem absent_lookup (hk : Bound k) (schedule : List (Fin k)) : Lookup (absentReplies k) hk schedule := by
  intro i remaining p s hp
  cases hp with
  | initial => exact store_lookup hk _ i
  | values _ hr => exact False.elim hr

theorem absent_outcome_iff (hk : Bound k) (schedule : List (Fin k)) (t : Store (Fin k)) (r : NativeResult) :
    Outcome (absentReplies k) schedule (store hk schedule) t r ↔ schedule = [] ∧ t = store hk schedule ∧ r = .values [] := by
  constructor
  · intro h
    cases h with
    | values hp =>
      cases hp with
      | initial => exact ⟨rfl, rfl, rfl⟩
      | values _ hr => exact False.elim hr
    | trap _ hr => exact False.elim hr
  · rintro ⟨rfl, rfl, rfl⟩
    exact .values .initial

theorem absent_finishes_iff (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (absentHost k) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec (absentHost k) c d res ↔
      schedule = [] ∧ d = done (store hk schedule) (.values []) ∧ res = .values [] := by
  rw [admitted_finishes_iff (absent_adequate hk schedule) (absent_lookup hk schedule) hi]
  constructor
  · rintro ⟨t, r, ho, _, hd, he⟩
    obtain ⟨hz, rfl, rfl⟩ := (absent_outcome_iff hk schedule t r).mp ho
    exact ⟨hz, hd, he⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, .values [], .values .initial, rfl, rfl, rfl⟩

theorem absent_singleton_pending (hk : Bound k) (i : Fin k) :
    Steps .spec (absentHost k) (entry hk [i]) (parked hk i [] [] (store hk [i])) := by
  apply (entry_prefix hk [i] (absentHost k)).trans
  apply Relation.ReflTransGen.single
  exact call_continuation_step hk i (store hk [i]) [] [] (store_lookup hk [i] i)

theorem absent_parked_terminal (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) (remaining : List (Fin k))
    (p : Values) (s : Store (Fin k)) (hp : History (absentReplies k) hk schedule (i :: remaining) p s) :
    ∀ d, ¬ Step .spec (absentHost k) (parked hk i remaining p s) d := by
  intro d hd
  rcases (parked_step_iff (absent_adequate hk schedule) (absent_lookup hk schedule) i remaining p s hp d).mp hd with
    ⟨q, t, hf, _⟩ | ⟨t, hf, _⟩ | ⟨hf, _⟩ <;> exact False.elim hf
end Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
