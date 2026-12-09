module
public import Silmaril.Wasm.V1.SOS.NativeDivergence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeDivergence.Tests
open CallNative Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

-- n0: D may be enabled EVERYWHERE, but no callback is reached.
example (reply : Nat → NativeResult) (D : Nat → Prop) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSequence.prepared 0)) ↔ b = .returns [] := by
  rw [runtime_observation_iff, CallDivergence.zero_behaviours]
  cases b <;> simp [Behaviour.map]
example : ¬ InstantiationDiverges (runtimeHost CallNative.emptyReply (fun _ => True))
    HostTransport.nativeStore (CallSequence.sourceModule 0) [.func ⟨0⟩] := by
  rw [runtime_divergence_iff]
  exact CallDivergence.reached_zero _ _

-- n1/n2 agree with installed exact Core divergence formulae, on the same entries.
example {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit} {R : CallSequence.Replies}
    {D : Silmaril.Wasm.Execution.Core.Store Unit → Prop} {S : CallerPolicy.Replies} {oldD : Prop}
    (ha : CallSequence.Adequate host R 1) (hl : CallSequence.Lookup R 1) (hd : CallDivergence.DivergenceAdequate host R D 1)
    (old : CallerPolicy.Adequate host S oldD) : CallDivergence.ReachedD R D 1 ↔ oldD := by
  rw [← CallDivergence.divergence_iff ha hl hd, ← CallerPolicy.divergence_iff old]
  rfl
example {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit} {R : CallSequence.Replies}
    {D : Silmaril.Wasm.Execution.Core.Store Unit → Prop}
    {F : Values → Silmaril.Wasm.Execution.Core.Store Unit → Prop} {T : Silmaril.Wasm.Execution.Core.Store Unit → Prop}
    {G : Silmaril.Wasm.Execution.Core.Store Unit → NativeResult → Silmaril.Wasm.Execution.Core.Store Unit → Prop}
    {D₀ : Prop} {D₁ : Silmaril.Wasm.Execution.Core.Store Unit → Prop}
    (ha : CallSequence.Adequate host R 2) (hl : CallSequence.Lookup R 2) (hd : CallDivergence.DivergenceAdequate host R D 2)
    (old : SequentialRaw.Adequate host F T G D₀ D₁) : CallDivergence.ReachedD R D 2 ↔ SequentialRaw.Divergent F D₀ D₁ := by
  rw [← CallDivergence.divergence_iff ha hl hd, ← SequentialRaw.divergence_iff old]
  rfl

-- Reusable actual infinite-step transport is exercised at configuration AND Instantiation level.
example : Silmaril.Wasm.Lime1.Execution.Diverges (runtimeHost CallNative.wordReply (fun k => k = 2))
      (NoStart.initial (CallSequence.prepared 3)).toLime ∧
    Silmaril.Wasm.Execution.Core.Diverges .spec (coreHost CallNative.wordReply (fun k => k = 2)) (CallSequence.invocation 3) :=
  Transport.divergence (runtime_compatible _ _) (core_compatible _ _)
    (instantiation_divergence_iff_initial.mp third_word_divergence) (CallNative.initial_core_related 3)
example : Silmaril.Wasm.Execution.Core.Diverges .spec (coreHost CallNative.wordReply (fun k => k = 2)) (CallSequence.entry 3) :=
  transported_divergence (runtime_compatible _ _) (core_compatible _ _) third_word_divergence

-- A D-lift MUST use the endpoint just produced by the second reply lift.
example {ns : NativeStore}
    (hn : History (runtimeHost CallNative.wordReply (fun k => k = 2)) 3 2 [.int .i32 7] ns)
    (hrel : CallerPolicy.StoreRel ns (CallSequence.bump (CallSequence.store 3))) :
    ∃ nt, runtimeHost CallNative.wordReply (fun k => k = 2) () ns [] (.returned nt (.values [.int .i32 8])) ∧
      History (runtimeHost CallNative.wordReply (fun k => k = 2)) 3 1 [.int .i32 7, .int .i32 8] nt ∧
      runtimeHost CallNative.wordReply (fun k => k = 2) () nt [] .diverged := by
  have hc₁ : CallSequence.History (CallNative.coreReplies CallNative.wordReply) 3 2 [.int .i32 7] (CallSequence.bump (CallSequence.store 3)) :=
    .values .initial ⟨rfl, rfl⟩
  have hc₂ : CallSequence.History (CallNative.coreReplies CallNative.wordReply) 3 1 [.int .i32 7, .int .i32 8] (CallSequence.bump (CallSequence.bump (CallSequence.store 3))) :=
    .values hc₁ ⟨rfl, rfl⟩
  obtain ⟨nt, hh, ht⟩ := runtime_reply_lift _ _ 3 1 [.int .i32 7] _ hc₁ ns hn hrel (.values [.int .i32 8]) _ ⟨rfl, rfl⟩
  have hn₂ : History (runtimeHost CallNative.wordReply (fun k => k = 2)) 3 1 [.int .i32 7, .int .i32 8] nt := .values hn hh
  exact ⟨nt, hh, hn₂, runtime_D_lift _ _ 3 0 [.int .i32 7, .int .i32 8] _ hc₂ nt hn₂ ht rfl⟩

-- Actual mixed native success / D, not finite success mistaken for no-divergence.
example : Instantiation (runtimeHost CallNative.emptyReply (fun k => k = 2)) HostTransport.nativeStore
    (CallSequence.sourceModule 3) [.func ⟨0⟩] ((CallNative.bump^[3]) (CallSequence.prepared 3).store) (CallSequence.prepared 3).module (.values []) := count_success _ 3
example : InstantiationDiverges (runtimeHost CallNative.emptyReply (fun k => k = 2)) HostTransport.nativeStore
    (CallSequence.sourceModule 3) [.func ⟨0⟩] := third_empty_divergence
example : V1.Execution.behavioursOf (runtimeHost CallNative.emptyReply (fun k => k = 2)) (NoStart.initial (CallSequence.prepared 3)) =
    {.returns [], .diverges} := by
  ext b
  rw [mixed_observations]
  simp
example (b : Behaviour Value) : b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.wordReply (fun k => k = 2))
    (NoStart.initial (CallSequence.prepared 3)) ↔ b = .diverges := word_third_observations b

-- NONVACUOUS unreachable final-store D: actual native execution reaches that exact store.
example : Instantiation (runtimeHost CallNative.emptyReply (fun k => k = 3)) HostTransport.nativeStore
    (CallSequence.sourceModule 3) [.func ⟨0⟩] ((CallNative.bump^[3]) (CallSequence.prepared 3).store) (CallSequence.prepared 3).module (.values []) := count_success _ 3
example : runtimeHost CallNative.emptyReply (fun k => k = 3) () ((CallNative.bump^[3]) (CallSequence.prepared 3).store) [] .diverged :=
  .inr ⟨rfl, rfl, rfl⟩
example : ¬ InstantiationDiverges (runtimeHost CallNative.emptyReply (fun k => k = 3)) HostTransport.nativeStore
    (CallSequence.sourceModule 3) [.func ⟨0⟩] := final_D_no_divergence 3
example (b : Behaviour Value) : b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.emptyReply (fun k => k = 3))
    (NoStart.initial (CallSequence.prepared 3)) ↔ b = .returns [] := final_D_observations 3 b

-- n4 trap really skips the fourth host despite enabled D at the REAL post-trap store.
example : Instantiation (runtimeHost CallNative.thirdTrapReply (fun k => k = 3)) HostTransport.nativeStore
    (CallSequence.sourceModule 4) [.func ⟨0⟩] (CallNative.bump (CallNative.bump (CallNative.bump (CallSequence.prepared 4).store)))
      (CallSequence.prepared 4).module .trap := third_trap_success _ 1
example : runtimeHost CallNative.thirdTrapReply (fun k => k = 3) ()
    (CallNative.bump (CallNative.bump (CallNative.bump (CallSequence.prepared 4).store))) [] .diverged := .inr ⟨rfl, rfl, rfl⟩
example : ¬ InstantiationDiverges (runtimeHost CallNative.thirdTrapReply (fun k => k = 3)) HostTransport.nativeStore
    (CallSequence.sourceModule 4) [.func ⟨0⟩] := post_trap_no_divergence 4
example (b : Behaviour Value) : b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.thirdTrapReply (fun k => k = 3))
    (NoStart.initial (CallSequence.prepared 4)) ↔ b = .traps := post_trap_observations b

-- Independence: both forward contracts AND returned ReplyLift hold, but D-lift fails.
-- The failure is at the inhabited initial history, not a vacuous uncallable store.
example : HostSemantics.Compatible V1.Func.toLime (CallNative.runtimeHost CallNative.emptyReply) (CallNative.runtimeHost CallNative.emptyReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (CallNative.runtimeHost CallNative.emptyReply) (coreHost CallNative.emptyReply (fun _ => True)) ∧
    ReplyLift (CallNative.runtimeHost CallNative.emptyReply) (CallNative.coreReplies CallNative.emptyReply) 1 ∧
    ¬ DLift (CallNative.runtimeHost CallNative.emptyReply) (CallNative.coreReplies CallNative.emptyReply) (fun _ => True) 1 := by
  refine ⟨CallNative.runtime_compatible _, ?_, CallNative.runtime_reply_lift _ 1, ?_⟩
  · rcases CallNative.core_compatible CallNative.emptyReply with ⟨hw, hm⟩
    constructor
    · exact hw
    · intro h s args out sc ho hs
      rcases ho with ⟨rfl, rfl⟩
      obtain ⟨o, hh, hmatch⟩ := hm h s [] (.returned (CallNative.bump s) (.values [])) sc ⟨rfl, rfl⟩ hs
      exact ⟨o, .inl hh, hmatch⟩
  · intro hd
    have hh := hd 0 [] (CallSequence.store 1) .initial (CallSequence.prepared 1).store .initial (CallNative.initial_related 1) trivial
    rcases hh with ⟨_, he⟩
    cases he

#print axioms pending_prefix
#print axioms host_divergence_step
#print axioms site_divergence
#print axioms initial_divergence_of_reached
#print axioms instantiation_divergence_iff_initial
#print axioms native_of_reached
#print axioms reached_lift
#print axioms transported_divergence
#print axioms divergence_iff
#print axioms native_reached_iff
#print axioms finite_run_iff
#print axioms native_behaviour_cases
#print axioms observation_iff
#print axioms observations
#print axioms instantiated_observations
#print axioms runtime_history_erase
#print axioms runtime_history_include
#print axioms runtime_lookup
#print axioms runtime_reply_lift
#print axioms runtime_D_lift
#print axioms runtime_compatible
#print axioms core_compatible
#print axioms runtime_divergence_iff
#print axioms runtime_observations
#print axioms runtime_behaviour_cases
#print axioms count_success
#print axioms third_empty_divergence
#print axioms third_word_divergence
#print axioms final_D_no_divergence
#print axioms post_trap_no_divergence
#print axioms third_trap_success
#print axioms runtime_observation_iff
#print axioms mixed_observations
#print axioms final_D_observations
#print axioms post_trap_observations
#print axioms word_third_observations
end Silmaril.Wasm.V1.SOS.NativeDivergence.Tests
