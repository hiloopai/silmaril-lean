module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Classification
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Models
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat} {host : HostSemantics (Fin k)}

theorem partial_prefix_cleanup (x y : Val) (tail : List Admin) (s : Store (Fin k)) :
    Step .spec host (trapped [x,y] tail s) (trapped [x] tail s) := by
  have hb := Step.trapInstrs (host := host) (P := Numerics.Profile.spec) (s := s) (f := frame k)
    (vs := [y]) (rest := []) (Or.inl (by simp))
  simpa [trapped, wrap, vals, List.append_assoc] using
    Step.ctxtFrame (Step.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) [x]))

theorem partial_tail_cleanup (w : List Val) (a : Admin) (tail : List Admin) (s : Store (Fin k)) :
    Step .spec host (trapped w (a :: tail) s) (trapped w tail s) := by
  have hb := Step.trapInstrs (host := host) (P := Numerics.Profile.spec) (s := s) (f := frame k)
    (vs := []) (rest := [a]) (Or.inr (by simp))
  simpa [trapped, wrap, vals, List.append_assoc] using
    Step.ctxtFrame (Step.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) w))

theorem nonvoid_frame_terminal (s : Store (Fin k)) (p : Values) (hne : p ≠ []) :
    ∀ d, ¬ Step .spec host (resultFrame s (.values p)) d := by
  intro d hs
  exact hne ((frame_step_iff s (.values p) d).mp hs).1

theorem mixed_word_no_finish {c : Config (Fin 3)}
    (hi : Instantiate .spec (updatingHost wordReply) ((input 3).mapCode V1.Func.toLime).toCore
      (source threeBound mixed) (coreSupplied 3) c) (d : Config (Fin 3)) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) c d res := word_no_finish threeBound mixed (by decide) hi d res

theorem mixed_trap_prefix : Steps .spec (updatingHost thirdTrapReply) (entry threeBound mixed)
    (trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩])
      (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))))) := by
  have h₁ : History (updatingReplies thirdTrapReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0]
      (bump ⟨0, by decide⟩ (store threeBound mixed)) := .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies thirdTrapReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201]
      (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))) := .values h₁ ⟨rfl, rfl⟩
  have hl := updating_lookup thirdTrapReply threeBound mixed
  have hf := hl _ _ _ _ h₂
  apply (history_reached (updating_adequate thirdTrapReply threeBound mixed) hl h₂).trans
  apply Relation.ReflTransGen.head (call_continuation_step threeBound ⟨1, by decide⟩ _ _ _ hf)
  exact Relation.ReflTransGen.single (SequentialRaw.generic_host_return (host := updatingHost thirdTrapReply) _ _ (frame 3)
    (CallSchedule.coreValues [.int .i32 0, .int .i32 201]) (calls threeBound [⟨0, by decide⟩]) 1 (⟨1, by decide⟩ : Fin 3) .trap hf ⟨rfl, rfl⟩)

theorem mixed_partial_trap_finish : Entry.Finishes .spec (updatingHost thirdTrapReply) (entry threeBound mixed)
    (done (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap) .trap := by
  refine ⟨mixed_trap_prefix.trans (Relation.ReflTransGen.head (partial_prefix_cleanup (.i32 0) (.i32 201) _ _) ?_), rfl⟩
  exact (trap_to_frame _ _ _).trans (Relation.ReflTransGen.single .trapFrame)
end Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
