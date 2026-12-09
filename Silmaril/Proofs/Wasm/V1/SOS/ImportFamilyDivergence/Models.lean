module
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Divergence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite
variable {k : Nat}

theorem updating_return_adequate (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) : Adequate (updatingDHost reply D) (updatingReplies reply) hk schedule := by
  intro i remaining p s hp t r
  constructor
  · rintro (hr | ⟨_, he, _⟩)
    · exact (updating_adequate reply hk schedule i remaining p s hp t r).mp hr
    · cases he
  · intro hr
    exact .inl ((updating_adequate reply hk schedule i remaining p s hp t r).mpr hr)

theorem updating_D_adequate (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    DivergenceAdequate (updatingDHost reply D) (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule := by
  intro i remaining p s hp
  constructor
  · rintro (⟨_, he⟩ | ⟨_, _, hD⟩)
    · cases he
    · exact hD
  · intro hD
    exact .inr ⟨rfl, rfl, hD⟩

theorem model_divergence_iff (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) : Diverges .spec (updatingDHost reply D) (entry hk schedule) ↔
      ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule :=
  divergence_iff (updating_return_adequate reply D hk schedule) (updating_lookup reply hk schedule) (updating_D_adequate reply D hk schedule)

theorem model_behaviour_iff (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (updatingDHost reply D) ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c)
    (b : Behaviour Val) : b ∈ behavioursOf .spec (updatingDHost reply D) c ↔
      (∃ t r, Outcome (updatingReplies reply) schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule) :=
  behaviour_iff (updating_return_adequate reply D hk schedule) (updating_lookup reply hk schedule) (updating_D_adequate reply D hk schedule) hi b

theorem updating_history_count (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (h : History (updatingReplies reply) hk schedule remaining p s) : s.globals.length + remaining.length = schedule.length := by
  induction h with
  | initial => change 0 + schedule.length = schedule.length; omega
  | values _ hr ih =>
    rcases hr with ⟨_, rfl⟩
    simp only [bump, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem updating_history_drop (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (h : History (updatingReplies reply) hk schedule remaining p s) : remaining = schedule.drop s.globals.length := by
  induction h with
  | initial => rfl
  | values _ hr ih =>
    rcases hr with ⟨_, rfl⟩
    have he := congrArg (List.drop 1) ih
    simpa [bump, List.drop_drop, Nat.add_comm] using he

theorem final_not_reached (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ ReachedD (updatingReplies reply) (fun i s => finalOnly schedule i s.globals.length) hk schedule := by
  rintro ⟨i, remaining, p, s, hp, hD⟩
  have hc := updating_history_count reply hp
  change s.globals.length = schedule.length at hD
  simp only [List.length_cons] at hc
  omega

theorem final_no_divergence (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges .spec (updatingDHost reply (finalOnly schedule)) (entry hk schedule) := by
  intro h
  exact final_not_reached reply hk schedule ((model_divergence_iff reply (finalOnly schedule) hk schedule).mp h)

theorem zero_no_divergence (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) :
    ¬ Diverges .spec (updatingDHost reply D) (entry hk []) := by
  intro h
  obtain ⟨i, remaining, p, s, hp, _⟩ := (model_divergence_iff reply D hk []).mp h
  have hn := segment_remaining_le hp
  simp only [List.length_cons, List.length_nil] at hn
  omega

theorem singleton_divergence (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (i : Fin k) (hD : D i 0) : Diverges .spec (updatingDHost reply D) (entry hk [i]) :=
  (model_divergence_iff reply D hk [i]).mpr ⟨i, [], [], store hk [i], .initial, hD⟩

/-- Finite exclusion remains independent of the infinite proof, even with added D. -/
theorem model_word_no_finish (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ [])
    {c : Config (Fin k)} (hi : Instantiate .spec (updatingDHost wordReply D) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    ¬ Entry.Finishes .spec (updatingDHost wordReply D) c d res := by
  intro hf
  obtain ⟨t, r, ho, hv, _, _⟩ := (admitted_finishes_iff (updating_return_adequate wordReply D hk schedule) (updating_lookup wordReply hk schedule) hi d res).mp hf
  obtain ⟨p, rfl, he⟩ := word_outcome_values ho
  change p = [] at hv
  subst p
  exact hne (List.length_eq_zero_iff.mp he.symm)

theorem absent_D_adequate (hk : Bound k) (schedule : List (Fin k)) :
    DivergenceAdequate (absentHost k) (absentReplies k) (fun _ _ => False) hk schedule := by
  intro i remaining p s hp
  exact Iff.rfl

theorem absent_no_divergence (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (absentHost k) ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c) :
    ¬ Diverges .spec (absentHost k) c := by
  intro h
  obtain ⟨_, _, _, _, _, hf⟩ := (admitted_divergence_iff (absent_adequate hk schedule) (absent_lookup hk schedule) (absent_D_adequate hk schedule) hi).mp h
  exact hf
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
