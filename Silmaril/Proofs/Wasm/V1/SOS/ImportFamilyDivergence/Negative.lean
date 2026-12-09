module
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Divergence
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Models
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite

theorem final_inhabited : ∃ t,
    History (updatingReplies emptyReply) threeBound mixed [] [] t ∧
    Entry.Finishes .spec (updatingDHost emptyReply (finalOnly mixed)) (entry threeBound mixed) (done t (.values [])) (.values []) ∧
    updatingDHost emptyReply (finalOnly mixed) (⟨1, by decide⟩ : Fin 3) t [] .diverged := by
  refine ⟨mixed.foldl (fun s i => bump i s) (store threeBound mixed), count_history threeBound mixed, ?_, ?_⟩
  · exact finishes_of_outcome (updating_return_adequate emptyReply (finalOnly mixed) threeBound mixed)
      (updating_lookup emptyReply threeBound mixed) (.values (count_history threeBound mixed)) rfl
  · exact .inr ⟨rfl, rfl, rfl⟩

theorem third_trap_history_count {remaining : List (Fin 3)} {p : Values} {s : Store (Fin 3)}
    (hp : History (updatingReplies thirdTrapReply) threeBound mixed remaining p s) : s.globals.length ≤ 2 := by
  induction hp with
  | initial => change 0 ≤ 2; omega
  | @values i remaining p q s t prior hr ih =>
    rcases hr with ⟨hq, rfl⟩
    have hn : s.globals.length ≠ 2 := by
      intro hc
      have he := updating_history_drop thirdTrapReply prior
      rw [hc] at he
      change i :: remaining = [⟨1, by decide⟩, ⟨0, by decide⟩] at he
      have hi := (List.cons.inj he).1
      subst i
      have ht : thirdTrapReply (⟨1, by decide⟩ : Fin 3) s.globals.length = .trap := by rw [hc]; rfl
      rw [ht] at hq
      cases hq
    simp only [bump, List.length_append, List.length_cons, List.length_nil]
    omega

theorem post_trap_not_reached : ¬ ReachedD (updatingReplies thirdTrapReply) (fun i s => postTrapOnly i s.globals.length) threeBound mixed := by
  rintro ⟨i, remaining, p, s, hp, hD⟩
  have hn := third_trap_history_count hp
  change s.globals.length = 3 at hD
  omega

theorem post_trap_no_divergence : ¬ Diverges .spec (updatingDHost thirdTrapReply postTrapOnly) (entry threeBound mixed) := by
  intro h
  exact post_trap_not_reached ((model_divergence_iff thirdTrapReply postTrapOnly threeBound mixed).mp h)

theorem post_trap_enabled : updatingDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3)
    (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) [] .diverged :=
  .inr ⟨rfl, rfl, rfl⟩

theorem third_trap_history : History (updatingReplies thirdTrapReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201]
    (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))) := by
  have h₁ : History (updatingReplies thirdTrapReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0]
      (bump ⟨0, by decide⟩ (store threeBound mixed)) := .values .initial ⟨rfl, rfl⟩
  exact .values h₁ ⟨rfl, rfl⟩

theorem post_trap_outcome : Outcome (updatingReplies thirdTrapReply) mixed (store threeBound mixed)
    (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap :=
  .trap third_trap_history ⟨rfl, rfl⟩

theorem post_trap_prefix : Steps .spec (updatingDHost thirdTrapReply postTrapOnly) (entry threeBound mixed)
    (trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩])
      (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))))) := by
  have hl := updating_lookup thirdTrapReply threeBound mixed
  have hf := hl _ _ _ _ third_trap_history
  apply (history_reached (updating_return_adequate thirdTrapReply postTrapOnly threeBound mixed) hl third_trap_history).trans
  apply Relation.ReflTransGen.head (call_continuation_step threeBound ⟨1, by decide⟩ _ _ _ hf)
  exact Relation.ReflTransGen.single (SequentialRaw.generic_host_return (host := updatingDHost thirdTrapReply postTrapOnly) _ _ (frame 3)
    (CallSchedule.coreValues [.int .i32 0, .int .i32 201]) (calls threeBound [⟨0, by decide⟩]) 1 (⟨1, by decide⟩ : Fin 3) .trap hf (.inl ⟨rfl, rfl⟩))

/-- Both partial cleanup rules occur in this actual trace, despite post-store D. -/
theorem post_trap_partial_finish : Entry.Finishes .spec (updatingDHost thirdTrapReply postTrapOnly) (entry threeBound mixed)
    (done (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap) .trap := by
  refine ⟨post_trap_prefix.trans (Relation.ReflTransGen.head (partial_prefix_cleanup (.i32 0) (.i32 201) _ _) ?_), rfl⟩
  apply Relation.ReflTransGen.head (partial_tail_cleanup [.i32 0] (.plain (.call (index threeBound ⟨0, by decide⟩))) [] _)
  exact (trap_to_frame _ _ _).trans (Relation.ReflTransGen.single .trapFrame)

theorem partial_cleanup_residues (s : Store (Fin 3)) :
    residue (.trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩]) s) = 4 ∧
    residue (.trapped [.i32 0] (calls threeBound [⟨0, by decide⟩]) s) = 3 ∧
    residue (.trapped [.i32 0] [] s) = 2 := ⟨rfl, rfl, rfl⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
