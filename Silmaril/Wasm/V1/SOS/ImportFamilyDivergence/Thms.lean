module
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Rank
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Divergence
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Positive
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Negative
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence
section
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {D : Fin k → Store (Fin k) → Prop}
variable {hk : Bound k} {schedule : List (Fin k)}


theorem eligible_reached {a : Control k} (he : EligibleD R D hk schedule a) : ReachedD R D hk schedule :=
  Proofs.eligible_reached he

theorem descent (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {a : Control k} {d : Config (Fin k)}
    (hp : Admitted R hk schedule a) (hs : Step .spec host (config hk schedule a) d) :
    ∃ b, d = config hk schedule b ∧ Admitted R hk schedule b ∧
      ((stage schedule b < stage schedule a ∨ (stage schedule b = stage schedule a ∧ residue b < residue a)) ∨
        (b = a ∧ EligibleD R D hk schedule a)) :=
  Proofs.descent ha hl hd hp hs

theorem reachable_descent (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {c e d : Config (Fin k)}
    (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c)
    (hr : Steps .spec host c e) (hs : Step .spec host e d) :
    ∃ a b, e = config hk schedule a ∧ d = config hk schedule b ∧ Admitted R hk schedule a ∧ Admitted R hk schedule b ∧
      ((stage schedule b < stage schedule a ∨ (stage schedule b = stage schedule a ∧ residue b < residue a)) ∨
        (b = a ∧ EligibleD R D hk schedule a)) :=
  Proofs.reachable_descent ha hl hd hi hr hs

theorem noneligible_descent (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {a : Control k} {d : Config (Fin k)}
    (hp : Admitted R hk schedule a) (hn : ¬ EligibleD R D hk schedule a) (hs : Step .spec host (config hk schedule a) d) :
    ∃ b, d = config hk schedule b ∧ Admitted R hk schedule b ∧
      (stage schedule b < stage schedule a ∨ (stage schedule b = stage schedule a ∧ residue b < residue a)) :=
  Proofs.noneligible_descent ha hl hd hp hn hs

theorem no_divergence (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) (hn : ¬ ReachedD R D hk schedule)
    {a : Control k} (hp : Admitted R hk schedule a) : ¬ Diverges .spec host (config hk schedule a) :=
  Proofs.no_divergence ha hl hd hn hp

end
section
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {D : Fin k → Store (Fin k) → Prop}
variable {hk : Bound k} {schedule : List (Fin k)}


theorem reached_site (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (hp : History R hk schedule (i :: remaining) p s) : Steps .spec host (entry hk schedule) (parked hk i remaining p s) :=
  Proofs.reached_site ha hl hp

theorem site_divergence (hl : Lookup R hk schedule) (hd : DivergenceAdequate host R D hk schedule)
    {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (hp : History R hk schedule (i :: remaining) p s) (hD : D i s) : Diverges .spec host (parked hk i remaining p s) :=
  Proofs.site_divergence hl hd hp hD

theorem divergence_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) : Diverges .spec host (entry hk schedule) ↔ ReachedD R D hk schedule :=
  Proofs.divergence_iff ha hl hd

theorem admitted_divergence_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {c : Config (Fin k)}
    (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c) :
    Diverges .spec host c ↔ ReachedD R D hk schedule :=
  Proofs.admitted_divergence_iff ha hl hd hi

theorem behaviour_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {c : Config (Fin k)}
    (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c)
    (b : Behaviour Val) : b ∈ behavioursOf .spec host c ↔
      (∃ t r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD R D hk schedule) :=
  Proofs.behaviour_iff ha hl hd hi b

end
section
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite
variable {k : Nat}


theorem updating_return_adequate (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) : Adequate (updatingDHost reply D) (updatingReplies reply) hk schedule :=
  Proofs.updating_return_adequate reply D hk schedule

theorem updating_D_adequate (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    DivergenceAdequate (updatingDHost reply D) (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule :=
  Proofs.updating_D_adequate reply D hk schedule

theorem model_divergence_iff (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) : Diverges .spec (updatingDHost reply D) (entry hk schedule) ↔
      ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule :=
  Proofs.model_divergence_iff reply D hk schedule

theorem model_behaviour_iff (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (updatingDHost reply D) ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c)
    (b : Behaviour Val) : b ∈ behavioursOf .spec (updatingDHost reply D) c ↔
      (∃ t r, Outcome (updatingReplies reply) schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule) :=
  Proofs.model_behaviour_iff reply D hk schedule hi b

theorem updating_history_count (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (h : History (updatingReplies reply) hk schedule remaining p s) : s.globals.length + remaining.length = schedule.length :=
  Proofs.updating_history_count reply h

theorem updating_history_drop (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (h : History (updatingReplies reply) hk schedule remaining p s) : remaining = schedule.drop s.globals.length :=
  Proofs.updating_history_drop reply h

theorem final_not_reached (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ ReachedD (updatingReplies reply) (fun i s => finalOnly schedule i s.globals.length) hk schedule :=
  Proofs.final_not_reached reply hk schedule

theorem final_no_divergence (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges .spec (updatingDHost reply (finalOnly schedule)) (entry hk schedule) :=
  Proofs.final_no_divergence reply hk schedule

theorem zero_no_divergence (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) :
    ¬ Diverges .spec (updatingDHost reply D) (entry hk []) :=
  Proofs.zero_no_divergence reply D hk

theorem singleton_divergence (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (i : Fin k) (hD : D i 0) : Diverges .spec (updatingDHost reply D) (entry hk [i]) :=
  Proofs.singleton_divergence reply D hk i hD

theorem model_word_no_finish (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ [])
    {c : Config (Fin k)} (hi : Instantiate .spec (updatingDHost wordReply D) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    ¬ Entry.Finishes .spec (updatingDHost wordReply D) c d res :=
  Proofs.model_word_no_finish D hk schedule hne hi d res

theorem absent_D_adequate (hk : Bound k) (schedule : List (Fin k)) :
    DivergenceAdequate (absentHost k) (absentReplies k) (fun _ _ => False) hk schedule :=
  Proofs.absent_D_adequate hk schedule

theorem absent_no_divergence (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (absentHost k) ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c) :
    ¬ Diverges .spec (absentHost k) c :=
  Proofs.absent_no_divergence hk schedule hi

end
section
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite


theorem mixed_first_history : History (updatingReplies wordReply) threeBound mixed
    [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed)) :=
  Proofs.mixed_first_history

theorem middle_pending : Steps .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed)
    (parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  Proofs.middle_pending

theorem middle_store_and_D :
    (bump (⟨0, by decide⟩ : Fin 3) (store threeBound mixed)).globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore] ∧
    updatingDHost wordReply atTwoOne (⟨2, by decide⟩ : Fin 3) (bump ⟨0, by decide⟩ (store threeBound mixed)) [] .diverged :=
  Proofs.middle_store_and_D

theorem middle_infinite_suffix : Diverges .spec (updatingDHost wordReply atTwoOne)
    (parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  Proofs.middle_infinite_suffix

theorem middle_divergence : Diverges .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed) :=
  Proofs.middle_divergence

theorem middle_admitted_divergence {c : Config (Fin 3)} (hi : Instantiate .spec (updatingDHost wordReply atTwoOne)
    ((input 3).mapCode V1.Func.toLime).toCore (source threeBound mixed) (coreSupplied 3) c) :
    Diverges .spec (updatingDHost wordReply atTwoOne) c :=
  Proofs.middle_admitted_divergence hi

theorem middle_success_and_divergence :
    Entry.Finishes .spec (updatingDHost emptyReply atTwoOne) (entry threeBound mixed)
      (done (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) (.values [])) (.values []) ∧
    Diverges .spec (updatingDHost emptyReply atTwoOne) (entry threeBound mixed) :=
  Proofs.middle_success_and_divergence

theorem wrong_token_pending : Steps .spec (updatingDHost wordReply atOneOne) (entry threeBound mixed)
    (parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  Proofs.wrong_token_pending

theorem wrong_token_enabled : updatingDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3)
    (bump ⟨0, by decide⟩ (store threeBound mixed)) [] .diverged ∧
    ¬ updatingDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) (bump ⟨0, by decide⟩ (store threeBound mixed)) [] .diverged :=
  Proofs.wrong_token_enabled

theorem wrong_token_self_step : Step .spec (updatingDHost wordReply atOneOne)
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed)))
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  Proofs.wrong_token_self_step

theorem wrong_token_not_reached : ¬ ReachedD (updatingReplies wordReply) (fun i s => atOneOne i s.globals.length) threeBound mixed :=
  Proofs.wrong_token_not_reached

theorem wrong_token_no_divergence : ¬ Diverges .spec (updatingDHost wordReply atOneOne) (entry threeBound mixed) :=
  Proofs.wrong_token_no_divergence

end
section
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite


theorem final_inhabited : ∃ t,
    History (updatingReplies emptyReply) threeBound mixed [] [] t ∧
    Entry.Finishes .spec (updatingDHost emptyReply (finalOnly mixed)) (entry threeBound mixed) (done t (.values [])) (.values []) ∧
    updatingDHost emptyReply (finalOnly mixed) (⟨1, by decide⟩ : Fin 3) t [] .diverged :=
  Proofs.final_inhabited

theorem third_trap_history_count {remaining : List (Fin 3)} {p : Values} {s : Store (Fin 3)}
    (hp : History (updatingReplies thirdTrapReply) threeBound mixed remaining p s) : s.globals.length ≤ 2 :=
  Proofs.third_trap_history_count hp

theorem post_trap_not_reached : ¬ ReachedD (updatingReplies thirdTrapReply) (fun i s => postTrapOnly i s.globals.length) threeBound mixed :=
  Proofs.post_trap_not_reached

theorem post_trap_no_divergence : ¬ Diverges .spec (updatingDHost thirdTrapReply postTrapOnly) (entry threeBound mixed) :=
  Proofs.post_trap_no_divergence

theorem post_trap_enabled : updatingDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3)
    (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) [] .diverged :=
  Proofs.post_trap_enabled

theorem third_trap_history : History (updatingReplies thirdTrapReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201]
    (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))) :=
  Proofs.third_trap_history

theorem post_trap_outcome : Outcome (updatingReplies thirdTrapReply) mixed (store threeBound mixed)
    (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap :=
  Proofs.post_trap_outcome

theorem post_trap_prefix : Steps .spec (updatingDHost thirdTrapReply postTrapOnly) (entry threeBound mixed)
    (trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩])
      (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))))) :=
  Proofs.post_trap_prefix

theorem post_trap_partial_finish : Entry.Finishes .spec (updatingDHost thirdTrapReply postTrapOnly) (entry threeBound mixed)
    (done (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap) .trap :=
  Proofs.post_trap_partial_finish

theorem partial_cleanup_residues (s : Store (Fin 3)) :
    residue (.trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩]) s) = 4 ∧
    residue (.trapped [.i32 0] (calls threeBound [⟨0, by decide⟩]) s) = 3 ∧
    residue (.trapped [.i32 0] [] s) = 2 :=
  Proofs.partial_cleanup_residues s

end
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence
