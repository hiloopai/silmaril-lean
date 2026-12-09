module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Thms
import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Tests
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

-- Real checked starts k, not schedule length; no body/module/store identification across cardinalities.
example : ¬ Diverges (nativeDHost (wordReply (k := 0)) (fun _ _ => True))
    (NoStart.initial (prepared (by decide : Bound 0) [])) := empty_no_divergence _ _ _
example : ¬ Diverges (nativeDHost (emptyReply (k := 1)) (fun _ _ => True))
    (NoStart.initial (prepared (by decide : Bound 1) [])) := empty_no_divergence _ _ _
example : InstantiationDiverges (nativeDHost (wordReply (k := 1)) (fun i n => i.val = 0 ∧ n = 0))
    (input 1) (sourceModule (by decide : Bound 1) [⟨0, by decide⟩]) (supplied 1) :=
  singleton_instantiation_divergence _ _ _ _ ⟨rfl, rfl⟩
example : InstantiationDiverges (nativeDHost (emptyReply (k := 2)) (fun i n => i.val = 1 ∧ n = 0))
    (input 2) (sourceModule (by decide : Bound 2) [⟨1, by decide⟩]) (supplied 2) :=
  singleton_instantiation_divergence _ _ _ _ ⟨rfl, rfl⟩
example : (prepared threeBound mixed).start = [.invoke ⟨3⟩] := rfl
example : mixed.length = 4 := rfl

-- A supplied explicit original trace: selected D at4, return201 at5, later D/constant suffix at7.
example (n : Nat) : Step (nativeDHost wordReply twoSites) (sampleTrace n) (sampleTrace (n + 1)) := sample_steps n
example : Diverges (nativeDHost wordReply twoSites) (NoStart.initial (prepared threeBound mixed)) := sample_divergence
example : InstantiationDiverges (nativeDHost wordReply twoSites) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  sample_instantiation_divergence
example : sampleTrace 4 = parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first := rfl
example : sampleTrace 7 = parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second := rfl
example : (sampleTrace 4).store.globals.map GlobalInst.value = [.int .i32 10] := rfl
example : (sampleTrace 7).store.globals.map GlobalInst.value = [.int .i32 10, .int .i32 12] := rfl
example : Step (nativeDHost wordReply twoSites) (sampleTrace 5) (sampleTrace 6) := sample_reply_two
example : ¬ ∀ m, sampleTrace (4 + m) = sampleTrace 4 := sample_not_constant_from_first
example (m : Nat) : sampleTrace (7 + m) = sampleTrace 7 := sample_constant_suffix m
example : ∃ n i remaining p s, History (nativeReplies (runtimeHost wordReply)) threeBound mixed (i :: remaining) p s ∧
    sampleTrace n = parked threeBound i remaining p s ∧ nativeDHost wordReply twoSites i s [] .diverged ∧
    sampleTrace (n + 1) = sampleTrace n ∧ n = 4 ∧ s = first ∧ p = [.int .i32 0] ∧ i = ⟨2, by decide⟩ := sample_extraction
example : ∃ n i remaining p s, History (nativeReplies (runtimeHost wordReply)) threeBound mixed (i :: remaining) p s ∧
    sampleTrace n = parked threeBound i remaining p s ∧ nativeDHost wordReply twoSites i s [] .diverged ∧
    (∀ m, sampleTrace (n + m) = sampleTrace n) ∧ 7 ≤ n ∧ s = second ∧ p = rawPrefix ∧ i = ⟨1, by decide⟩ := sample_suffix_extraction

-- Wrong token D is genuinely enabled at the SAME actual native store, but not the scheduled host.
example : Steps (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) (sampleTrace 4) := wrong_actual_pending
example : nativeDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3) first [] .diverged ∧
    ¬ nativeDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) first [] .diverged := wrong_enabled_same_store
example : Step (nativeDHost wordReply atOneOne) (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first)
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first) := wrong_other_local_step
example : ¬ Diverges (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) := wrong_no_divergence
example : ¬ Diverges (nativeDHost emptyReply (finalOnly mixed)) (NoStart.initial (prepared threeBound mixed)) := final_no_divergence _ _ _
example : Instantiation (nativeDHost emptyReply (finalOnly mixed)) (input 3) (sourceModule threeBound mixed) (supplied 3)
    fourth (moduleInstance 3) (.values []) ∧ nativeDHost emptyReply (finalOnly mixed) (⟨0, by decide⟩ : Fin 3) fourth [] .diverged := final_inhabited
example : ¬ Diverges (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed)) := post_trap_no_divergence
example : Instantiation (nativeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed) (supplied 3)
    third (moduleInstance 3) .trap ∧ nativeDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3) third [] .diverged := post_trap_inhabited

-- Both genuinely partial trap cleanup directions are actually reached even with enabled posttrap D.
example : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) := post_trap_partial_prefix
example : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix [] third) := post_trap_partial_tail
example : rank mixed (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) = (2, 4) := rfl
example : rank mixed (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) = (2, 3) := rfl
example : rank mixed (trapped rawPrefix [] third) = (2, 3) := rfl
example : ¬ Diverges noHostCalls (NoStart.initial (prepared threeBound mixed)) := absent_no_divergence _ _
example : Steps noHostCalls (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨0, by decide⟩ [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [] (prepared threeBound mixed).store) := absent_pending _ _ _

example : ¬ Diverges (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed)) := runtime_no_divergence _ _ _
example : Adequate (runtimeHost wordReply) (nativeReplies (runtimeHost wordReply)) threeBound mixed ∧
    Lookup (nativeReplies (runtimeHost wordReply)) threeBound mixed ∧
    Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed)) (sampleTrace 4) ∧
    ¬ DivergenceAdequate (runtimeHost wordReply) (nativeReplies (runtimeHost wordReply))
      (fun i s => atTwoOne i s.globals.length) threeBound mixed := returned_not_D_adequacy

-- Every ORIGINAL trace, not an alternate native run; returned adequacy and exact lookup remain explicit.
example {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n i remaining p s, History R hk schedule (i :: remaining) p s ∧ g n = parked hk i remaining p s ∧
      host i s [] .diverged ∧ g (n + 1) = g n ∧ Steps host (NoStart.initial (prepared hk schedule)) (g n) ∧
      ∀ m < n, Lt (rank schedule (g (m + 1))) (rank schedule (g m)) := original_first_self_step ha hl g h0 hs
example {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (g : Nat → V1.Execution.Config (Fin k)) (h0 : g 0 = NoStart.initial (prepared hk schedule))
    (hs : ∀ n, Step host (g n) (g (n + 1))) :
    ∃ n, Eligible host R hk schedule (g n) ∧ ∀ m, g (n + m) = g n := constant_suffix ha hl g h0 hs
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Tests
