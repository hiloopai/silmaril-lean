module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Rank
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Cleanup
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Descent
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Trace
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Divergence
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Positive
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Negative
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Independence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution


theorem sourceCalls_values (p : Values) (tail : List Admin) : sourceCalls (values p ++ tail) = sourceCalls tail :=
  Proofs.sourceCalls_values p tail

theorem sourceCalls_calls {k : Nat} (hk : Bound k) (remaining : List (Fin k)) :
    sourceCalls (nativeCalls hk remaining) = remaining.length :=
  Proofs.sourceCalls_calls hk remaining

theorem rank_body {k : Nat} (hk : Bound k) (schedule remaining : List (Fin k)) (p : Values) (s : NativeStore k) :
    rank schedule (nativeBody hk remaining p s) = (2 * remaining.length + 2, 0) :=
  Proofs.rank_body hk schedule remaining p s

theorem rank_parked {k : Nat} (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) (remaining : List (Fin k))
    (p : Values) (s : NativeStore k) : rank schedule (parked hk i remaining p s) = (2 * remaining.length + 3, 0) :=
  Proofs.rank_parked hk schedule i remaining p s

theorem rank_trapped {k : Nat} (schedule : List (Fin k)) (p : Values) (tail : List Admin) (s : NativeStore k) :
    rank schedule (trapped p tail s) = (2, p.length + tail.length + 1) :=
  Proofs.rank_trapped schedule p tail s

theorem rank_entry {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    rank schedule (NoStart.initial (prepared hk schedule)) = (2 * schedule.length + 3, 0) :=
  Proofs.rank_entry hk schedule

theorem rank_frame {k : Nat} (schedule : List (Fin k)) (s : NativeStore k) (r : NativeResult) :
    rank schedule (nativeResultFrame s r) = (1, 0) :=
  Proofs.rank_frame schedule s r

theorem rank_done {k : Nat} (schedule : List (Fin k)) (s : NativeStore k) (r : NativeResult) :
    rank schedule (nativeDone s r) = (0, 0) :=
  Proofs.rank_done schedule s r

theorem rank_control {k : Nat} (hk : Bound k) (schedule : List (Fin k)) (c : Control k) :
    rank schedule (config hk schedule c) = controlRank schedule c :=
  Proofs.rank_control hk schedule c

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

/-- Every actual native step at a trap strictly removes residue, including either partial cleanup direction. -/

theorem trap_strict_inv {H : Type} {host : HostSemantics H} {c d : V1.Execution.Config H}
    (h : Step host c d) {p : List Value} {tail : List Admin}
    (hc : c.code = values p ++ .trap :: tail) :
    d.store = c.store ∧ d.frame = c.frame ∧ ∃ q rest,
      d.code = values q ++ .trap :: rest ∧ q.length + rest.length < p.length + tail.length :=
  Proofs.trap_strict_inv h hc

theorem trapped_strict_successor {k : Nat} {host : NativeHost k} {p : Values} {tail : List Admin}
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} (h : Step host (trapped p tail s) d) :
    (∃ q rest, d = trapped q rest s ∧ q.length + rest.length < p.length + tail.length) ∨
      d = nativeResultFrame s .trap :=
  Proofs.trapped_strict_successor h

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

/-- Every actual native step either strictly descends or is a SAME-configuration eligible host-D step. -/

theorem descent {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : Lookup R hk schedule) {c : Control k} (hadm : Admitted R hk schedule c)
    {d : V1.Execution.Config (Fin k)} (hs : Step host (config hk schedule c) d) :
    Lt (rank schedule d) (rank schedule (config hk schedule c)) ∨
      (Eligible host R hk schedule (config hk schedule c) ∧ d = config hk schedule c) :=
  Proofs.descent hl hadm hs

theorem reachable_descent {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c d : V1.Execution.Config (Fin k)} (hc : Steps host (NoStart.initial (prepared hk schedule)) c)
    (hs : Step host c d) : Lt (rank schedule d) (rank schedule c) ∨ (Eligible host R hk schedule c ∧ d = c) :=
  Proofs.reachable_descent ha hl hc hs

theorem trace_prefix {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) (n : Nat) : Steps host (NoStart.initial (prepared hk schedule)) (g n) :=
  Proofs.trace_prefix g h0 hs n

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

/-- The minimum is ATTAINED along the given sequence, not in an alternate execution. -/

theorem attained_min (f : Nat → Nat × Nat) : ∃ n, ∀ m, ¬ Lt (f m) (f n) :=
  Proofs.attained_min f

theorem constant_suffix {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n, Eligible host R hk schedule (g n) ∧ ∀ m, g (n + m) = g n :=
  Proofs.constant_suffix ha hl g h0 hs

theorem original_constant_suffix {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n i remaining p s, History R hk schedule (i :: remaining) p s ∧
      g n = parked hk i remaining p s ∧ host i s [] .diverged ∧
      Steps host (NoStart.initial (prepared hk schedule)) (g n) ∧ ∀ m, g (n + m) = g n :=
  Proofs.original_constant_suffix ha hl g h0 hs

theorem original_first_self_step {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n i remaining p s, History R hk schedule (i :: remaining) p s ∧
      g n = parked hk i remaining p s ∧ host i s [] .diverged ∧ g (n + 1) = g n ∧
      Steps host (NoStart.initial (prepared hk schedule)) (g n) ∧
      ∀ m < n, Lt (rank schedule (g (m + 1))) (rank schedule (g m)) :=
  Proofs.original_first_self_step ha hl g h0 hs

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution


theorem eligible_self_step {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : Lookup R hk schedule) {c : V1.Execution.Config (Fin k)} (he : Eligible host R hk schedule c) : Step host c c :=
  Proofs.eligible_self_step hl he

theorem divergence_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) :
    Diverges host (NoStart.initial (prepared hk schedule)) ↔ ReachedD host R hk schedule :=
  Proofs.divergence_iff ha hl

theorem instantiation_divergence_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) :
    InstantiationDiverges host (input k) (sourceModule hk schedule) (supplied k) ↔ ReachedD host R hk schedule :=
  Proofs.instantiation_divergence_iff ha hl

theorem policy_divergence_iff {k : Nat} {host : NativeHost k} {R : Policy k} {D : Fin k → NativeStore k → Prop}
    {hk : Bound k} {schedule : List (Fin k)} (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hD : DivergenceAdequate host R D hk schedule) :
    Diverges host (NoStart.initial (prepared hk schedule)) ↔
      ∃ i remaining p s, History R hk schedule (i :: remaining) p s ∧ D i s :=
  Proofs.policy_divergence_iff ha hl hD

theorem no_divergence {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hD : ¬ ReachedD host R hk schedule) :
    ¬ Diverges host (NoStart.initial (prepared hk schedule)) :=
  Proofs.no_divergence ha hl hD

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem model_returned_adequate {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (nativeDHost reply D) (nativeReplies (runtimeHost reply)) hk schedule :=
  Proofs.model_returned_adequate reply D hk schedule

theorem model_D_adequate {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    DivergenceAdequate (nativeDHost reply D) (nativeReplies (runtimeHost reply)) (fun i s => D i s.globals.length) hk schedule :=
  Proofs.model_D_adequate reply D hk schedule

theorem model_divergence_iff {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    Diverges (nativeDHost reply D) (NoStart.initial (prepared hk schedule)) ↔
      ∃ i remaining p s, History (nativeReplies (runtimeHost reply)) hk schedule (i :: remaining) p s ∧ D i s.globals.length :=
  Proofs.model_divergence_iff reply D hk schedule

theorem model_history_count {k : Nat} (reply : Fin k → Nat → NativeResult) {hk : Bound k}
    {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History (nativeReplies (runtimeHost reply)) hk schedule remaining p s) :
    s.globals.length + remaining.length = schedule.length :=
  Proofs.model_history_count reply hh

theorem model_history_drop {k : Nat} (reply : Fin k → Nat → NativeResult) {hk : Bound k}
    {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History (nativeReplies (runtimeHost reply)) hk schedule remaining p s) :
    remaining = schedule.drop s.globals.length :=
  Proofs.model_history_drop reply hh

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution


theorem first_history : History (nativeReplies (runtimeHost wordReply)) threeBound mixed
    [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first :=
  Proofs.first_history

theorem sample_self_two : Step (nativeDHost wordReply twoSites) (sampleTrace 4) (sampleTrace 5) :=
  Proofs.sample_self_two

theorem sample_reply_two : Step (nativeDHost wordReply twoSites) (sampleTrace 5) (sampleTrace 6) :=
  Proofs.sample_reply_two

theorem sample_self_one : Step (nativeDHost wordReply twoSites) (sampleTrace 7) (sampleTrace 7) :=
  Proofs.sample_self_one

theorem sample_steps (n : Nat) : Step (nativeDHost wordReply twoSites) (sampleTrace n) (sampleTrace (n + 1)) :=
  Proofs.sample_steps n

theorem sample_divergence : Diverges (nativeDHost wordReply twoSites) (NoStart.initial (prepared threeBound mixed)) :=
  Proofs.sample_divergence

theorem sample_before_first (m : Nat) (hm : m < 4) : Lt (rank mixed (sampleTrace (m + 1))) (rank mixed (sampleTrace m)) :=
  Proofs.sample_before_first m hm

theorem sample_first_iff (n : Nat) :
    (sampleTrace (n + 1) = sampleTrace n ∧ ∀ m < n, Lt (rank mixed (sampleTrace (m + 1))) (rank mixed (sampleTrace m))) ↔ n = 4 :=
  Proofs.sample_first_iff n

theorem sample_constant_suffix (m : Nat) : sampleTrace (7 + m) = sampleTrace 7 :=
  Proofs.sample_constant_suffix m

theorem sample_not_constant_from_first : ¬ ∀ m, sampleTrace (4 + m) = sampleTrace 4 :=
  Proofs.sample_not_constant_from_first

theorem sample_exact_sites :
    sampleTrace 4 = parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first ∧
    sampleTrace 7 = parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second ∧
    (sampleTrace 4).store.globals.map GlobalInst.value = [.int .i32 10] ∧
    (sampleTrace 7).store.globals.map GlobalInst.value = [.int .i32 10, .int .i32 12] :=
  Proofs.sample_exact_sites

theorem parked_identity {k : Nat} {hk : Bound k} {i j : Fin k} {remaining rest : List (Fin k)}
    {p q : Values} {s t : NativeStore k} (he : parked hk i remaining p s = parked hk j rest q t) :
    s = t ∧ p = q ∧ i = j :=
  Proofs.parked_identity he

theorem sample_extraction : ∃ n i remaining p s,
    History (nativeReplies (runtimeHost wordReply)) threeBound mixed (i :: remaining) p s ∧
    sampleTrace n = parked threeBound i remaining p s ∧ nativeDHost wordReply twoSites i s [] .diverged ∧
    sampleTrace (n + 1) = sampleTrace n ∧ n = 4 ∧ s = first ∧ p = [.int .i32 0] ∧ i = ⟨2, by decide⟩ :=
  Proofs.sample_extraction

theorem sample_suffix_index (n : Nat) (hc : ∀ m, sampleTrace (n + m) = sampleTrace n) : 7 ≤ n :=
  Proofs.sample_suffix_index n hc

theorem sample_suffix_extraction : ∃ n i remaining p s,
    History (nativeReplies (runtimeHost wordReply)) threeBound mixed (i :: remaining) p s ∧
    sampleTrace n = parked threeBound i remaining p s ∧ nativeDHost wordReply twoSites i s [] .diverged ∧
    (∀ m, sampleTrace (n + m) = sampleTrace n) ∧ 7 ≤ n ∧ s = second ∧ p = rawPrefix ∧ i = ⟨1, by decide⟩ :=
  Proofs.sample_suffix_extraction

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem wrong_no_divergence : ¬ Diverges (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) :=
  Proofs.wrong_no_divergence

theorem wrong_actual_pending : Steps (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) (sampleTrace 4) :=
  Proofs.wrong_actual_pending

theorem wrong_enabled_same_store : nativeDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3) first [] .diverged ∧
    ¬ nativeDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) first [] .diverged :=
  Proofs.wrong_enabled_same_store

theorem wrong_other_local_step : Step (nativeDHost wordReply atOneOne)
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first)
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first) :=
  Proofs.wrong_other_local_step

theorem wrong_other_not_reachable : ¬ Steps (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first) :=
  Proofs.wrong_other_not_reachable

theorem final_no_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges (nativeDHost reply (finalOnly schedule)) (NoStart.initial (prepared hk schedule)) :=
  Proofs.final_no_divergence reply hk schedule

theorem final_inhabited : Instantiation (nativeDHost emptyReply (finalOnly mixed)) (input 3) (sourceModule threeBound mixed)
    (supplied 3) fourth (moduleInstance 3) (.values []) ∧
    nativeDHost emptyReply (finalOnly mixed) (⟨0, by decide⟩ : Fin 3) fourth [] .diverged :=
  Proofs.final_inhabited

theorem third_trap_history_bound {remaining : List (Fin 3)} {p : Values} {s : NativeStore 3}
    (hh : History (nativeReplies (runtimeHost thirdTrapReply)) threeBound mixed remaining p s) : s.globals.length ≤ 2 :=
  Proofs.third_trap_history_bound hh

theorem post_trap_no_divergence : ¬ Diverges (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed)) :=
  Proofs.post_trap_no_divergence

theorem post_trap_inhabited : Instantiation (nativeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed)
    (supplied 3) third (moduleInstance 3) .trap ∧
    nativeDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3) third [] .diverged :=
  Proofs.post_trap_inhabited

theorem post_trap_raw_reached : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  Proofs.post_trap_raw_reached

theorem post_trap_partial_prefix : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  Proofs.post_trap_partial_prefix

theorem post_trap_partial_tail : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix [] third) :=
  Proofs.post_trap_partial_tail

theorem empty_no_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) :
    ¬ Diverges (nativeDHost reply D) (NoStart.initial (prepared hk [])) :=
  Proofs.empty_no_divergence reply D hk

theorem absent_no_divergence {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges noHostCalls (NoStart.initial (prepared hk schedule)) :=
  Proofs.absent_no_divergence hk schedule

end
section
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution


theorem runtime_no_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges (runtimeHost reply) (NoStart.initial (prepared hk schedule)) :=
  Proofs.runtime_no_divergence reply hk schedule

theorem returned_not_D_adequacy :
    Adequate (runtimeHost wordReply) (nativeReplies (runtimeHost wordReply)) threeBound mixed ∧
    Lookup (nativeReplies (runtimeHost wordReply)) threeBound mixed ∧
    Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed)) (sampleTrace 4) ∧
    ¬ DivergenceAdequate (runtimeHost wordReply) (nativeReplies (runtimeHost wordReply))
      (fun i s => atTwoOne i s.globals.length) threeBound mixed :=
  Proofs.returned_not_D_adequacy

theorem independent_global_gap :
    Diverges (nativeDHost wordReply twoSites) (NoStart.initial (prepared threeBound mixed)) ∧
    ¬ Diverges (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed)) :=
  Proofs.independent_global_gap

theorem sample_instantiation_divergence : InstantiationDiverges (nativeDHost wordReply twoSites)
    (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  Proofs.sample_instantiation_divergence

theorem singleton_instantiation_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (i : Fin k) (hD : D i 0) :
    InstantiationDiverges (nativeDHost reply D) (input k) (sourceModule hk [i]) (supplied k) :=
  Proofs.singleton_instantiation_divergence reply D hk i hD

end
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces
