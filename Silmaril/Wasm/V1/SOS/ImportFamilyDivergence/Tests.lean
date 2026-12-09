module
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Thms
import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Tests
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite

example : ¬ Diverges .spec (updatingDHost (emptyReply (k := 0)) (fun _ _ => True)) (entry (by decide : Bound 0) []) :=
  zero_no_divergence emptyReply _ _
example : Diverges .spec (updatingDHost (emptyReply (k := 1)) (fun _ _ => True)) (entry (by decide : Bound 1) [⟨0, by decide⟩]) :=
  singleton_divergence emptyReply _ _ _ trivial
example : Diverges .spec (updatingDHost (wordReply (k := 2)) (fun i _ => i.val = 1)) (entry (by decide : Bound 2) [⟨1, by decide⟩]) :=
  singleton_divergence wordReply _ _ _ rfl

-- Actual prepared k3 entry, actual middle token2 reached with prefix[0]/store[10].
example : Instantiate .spec (updatingDHost wordReply atTwoOne) ((input 3).mapCode V1.Func.toLime).toCore
    (source threeBound mixed) (coreSupplied 3) (entry threeBound mixed) := exists_entry threeBound mixed _
example : Diverges .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed) := middle_divergence
example (d : Config (Fin 3)) (res : Result) : ¬ Entry.Finishes .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed) d res :=
  model_word_no_finish atTwoOne threeBound mixed (by decide) (exists_entry threeBound mixed _) d res
example : Steps .spec (updatingDHost wordReply atOneOne) (entry threeBound mixed)
    (parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) := wrong_token_pending
example : ¬ Diverges .spec (updatingDHost wordReply atOneOne) (entry threeBound mixed) := wrong_token_no_divergence
example (d : Config (Fin 3)) (res : Result) : ¬ Entry.Finishes .spec (updatingDHost wordReply atOneOne) (entry threeBound mixed) d res :=
  model_word_no_finish atOneOne threeBound mixed (by decide) (exists_entry threeBound mixed _) d res
example : ¬ Diverges .spec (updatingDHost emptyReply (finalOnly mixed)) (entry threeBound mixed) := final_no_divergence emptyReply threeBound mixed
example : ¬ Diverges .spec (updatingDHost thirdTrapReply postTrapOnly) (entry threeBound mixed) := post_trap_no_divergence

private abbrev trapStore : Store (Fin 3) := bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))

-- Both actual partial cleanup rules are covered by strict NON-D rank descent.
example : ∃ b, trapped [.i32 0] (calls threeBound [⟨0, by decide⟩]) trapStore = config threeBound mixed b ∧
    Admitted (updatingReplies thirdTrapReply) threeBound mixed b ∧
    (stage mixed b < 2 ∨ (stage mixed b = 2 ∧ residue b < 4)) :=
  noneligible_descent (updating_return_adequate thirdTrapReply postTrapOnly threeBound mixed) (updating_lookup thirdTrapReply threeBound mixed)
    (updating_D_adequate thirdTrapReply postTrapOnly threeBound mixed)
    (a := .trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩]) trapStore) post_trap_outcome (fun h => h)
    (partial_prefix_cleanup (.i32 0) (.i32 201) _ _)
example : ∃ b, trapped [.i32 0, .i32 201] [] trapStore = config threeBound mixed b ∧
    Admitted (updatingReplies thirdTrapReply) threeBound mixed b ∧
    (stage mixed b < 2 ∨ (stage mixed b = 2 ∧ residue b < 4)) :=
  noneligible_descent (updating_return_adequate thirdTrapReply postTrapOnly threeBound mixed) (updating_lookup thirdTrapReply threeBound mixed)
    (updating_D_adequate thirdTrapReply postTrapOnly threeBound mixed)
    (a := .trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩]) trapStore) post_trap_outcome (fun h => h)
    (partial_tail_cleanup [.i32 0, .i32 201] (.plain (.call (index threeBound ⟨0, by decide⟩))) [] _)

-- Genuine preparation + reached no-response invocation + global infinite-trace exclusion.
example (hk : Bound 2) (i : Fin 2) : Instantiate .spec (absentHost 2) ((input 2).mapCode V1.Func.toLime).toCore
    (source hk [i]) (coreSupplied 2) (entry hk [i]) := exists_entry hk [i] _
example (hk : Bound 2) (i : Fin 2) : Steps .spec (absentHost 2) (entry hk [i]) (parked hk i [] [] (store hk [i])) := absent_singleton_pending hk i
example (hk : Bound 2) (i : Fin 2) : ¬ Diverges .spec (absentHost 2) (entry hk [i]) :=
  absent_no_divergence hk [i] (exists_entry hk [i] _)
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Tests
