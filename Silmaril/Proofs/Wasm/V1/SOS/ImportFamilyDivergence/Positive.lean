module
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Divergence
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Models
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite

theorem mixed_first_history : History (updatingReplies wordReply) threeBound mixed
    [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed)) :=
  .values .initial ⟨rfl, rfl⟩

theorem middle_pending : Steps .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed)
    (parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  reached_site (updating_return_adequate wordReply atTwoOne threeBound mixed) (updating_lookup wordReply threeBound mixed) mixed_first_history

theorem middle_store_and_D :
    (bump (⟨0, by decide⟩ : Fin 3) (store threeBound mixed)).globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore] ∧
    updatingDHost wordReply atTwoOne (⟨2, by decide⟩ : Fin 3) (bump ⟨0, by decide⟩ (store threeBound mixed)) [] .diverged :=
  ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem middle_infinite_suffix : Diverges .spec (updatingDHost wordReply atTwoOne)
    (parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  site_divergence (updating_lookup wordReply threeBound mixed) (updating_D_adequate wordReply atTwoOne threeBound mixed)
    mixed_first_history ⟨rfl, rfl⟩

theorem middle_divergence : Diverges .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed) :=
  InfiniteTrace.of_steps middle_pending middle_infinite_suffix

theorem middle_admitted_divergence {c : Config (Fin 3)} (hi : Instantiate .spec (updatingDHost wordReply atTwoOne)
    ((input 3).mapCode V1.Func.toLime).toCore (source threeBound mixed) (coreSupplied 3) c) :
    Diverges .spec (updatingDHost wordReply atTwoOne) c := by
  rw [instantiate_inv threeBound mixed hi]
  exact middle_divergence

theorem middle_success_and_divergence :
    Entry.Finishes .spec (updatingDHost emptyReply atTwoOne) (entry threeBound mixed)
      (done (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) (.values [])) (.values []) ∧
    Diverges .spec (updatingDHost emptyReply atTwoOne) (entry threeBound mixed) := by
  constructor
  · exact finishes_of_outcome (updating_return_adequate emptyReply atTwoOne threeBound mixed) (updating_lookup emptyReply threeBound mixed)
      (.values (count_history threeBound mixed)) rfl
  · apply (model_divergence_iff emptyReply atTwoOne threeBound mixed).mpr
    exact ⟨⟨2, by decide⟩, [⟨1, by decide⟩, ⟨0, by decide⟩], [], bump ⟨0, by decide⟩ (store threeBound mixed),
      .values .initial ⟨rfl, rfl⟩, rfl, rfl⟩

theorem wrong_token_pending : Steps .spec (updatingDHost wordReply atOneOne) (entry threeBound mixed)
    (parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  reached_site (updating_return_adequate wordReply atOneOne threeBound mixed) (updating_lookup wordReply threeBound mixed) mixed_first_history

theorem wrong_token_enabled : updatingDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3)
    (bump ⟨0, by decide⟩ (store threeBound mixed)) [] .diverged ∧
    ¬ updatingDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) (bump ⟨0, by decide⟩ (store threeBound mixed)) [] .diverged := by
  constructor
  · exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · rintro (⟨_, he⟩ | ⟨_, _, hi, _⟩)
    · cases he
    · cases hi

/-- Genuine OTHER-token local configuration, NOT the actual scheduled prefix. -/
theorem wrong_token_self_step : Step .spec (updatingDHost wordReply atOneOne)
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed)))
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  SequentialRaw.generic_host_div _ (frame 3) (CallSchedule.coreValues [.int .i32 0]) (calls threeBound [⟨1, by decide⟩, ⟨0, by decide⟩]) 1 (⟨1, by decide⟩ : Fin 3)
    (store_lookup threeBound mixed ⟨1, by decide⟩) wrong_token_enabled.1

theorem wrong_token_not_reached : ¬ ReachedD (updatingReplies wordReply) (fun i s => atOneOne i s.globals.length) threeBound mixed := by
  rintro ⟨i, remaining, p, s, hp, hi, hc⟩
  have he := updating_history_drop wordReply hp
  rw [hc] at he
  change i :: remaining = [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] at he
  have hh := congrArg Fin.val (List.cons.inj he).1
  simp only at hh
  omega

theorem wrong_token_no_divergence : ¬ Diverges .spec (updatingDHost wordReply atOneOne) (entry threeBound mixed) := by
  intro h
  exact wrong_token_not_reached ((model_divergence_iff wordReply atOneOne threeBound mixed).mp h)
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
