module
public import Silmaril.Wasm.V1.SOS.NativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeDivergence
import Silmaril.Proofs.Wasm.V1.SOS.NativeDivergenceObservations
import Silmaril.Proofs.Wasm.V1.SOS.NativeDivergenceInstances
import Silmaril.Proofs.Wasm.V1.SOS.NativeDivergenceWitness

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeDivergence
open CallNative Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {src : NativeHost} {R : CallSequence.Replies} {n : Nat}
variable {D : Silmaril.Wasm.Execution.Core.Store Unit → Prop}
variable {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}

theorem pending_prefix (hl : Lookup src n) {k : Nat} {p : Values} {s : NativeStore}
    (hp : History src n (k+1) p s) : Steps src (NoStart.initial (CallSequence.prepared n)) (parked k p s) := Proofs.pending_prefix hl hp

theorem host_divergence_step (s : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hd : src () s [] .diverged) :
    Step src (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) := Proofs.host_divergence_step s p tail hf hd

theorem site_divergence (hl : Lookup src n) {k : Nat} {p : Values} {s : NativeStore}
    (hp : History src n (k+1) p s) (hd : src () s [] .diverged) : Diverges src (parked k p s) := Proofs.site_divergence hl hp hd

theorem initial_divergence_of_reached (hl : Lookup src n) (hr : ReachedNativeD src n) :
    Diverges src (NoStart.initial (CallSequence.prepared n)) := Proofs.initial_divergence_of_reached hl hr

theorem instantiation_divergence_iff_initial :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔
      Diverges src (NoStart.initial (CallSequence.prepared n)) := Proofs.instantiation_divergence_iff_initial

theorem native_of_reached (hl : Lookup src n) (hr : ReachedNativeD src n) :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] := Proofs.native_of_reached hl hr

theorem reached_lift (hs : ReplyLift src R n) (hd : DLift src R D n) (hr : CallDivergence.ReachedD R D n) :
    ReachedNativeD src n := Proofs.reached_lift hs hd hr

theorem transported_divergence {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hn : InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]) :
    Silmaril.Wasm.Execution.Core.Diverges .spec host (CallSequence.entry n) := Proofs.transported_divergence hl hc hn

theorem divergence_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔
      CallDivergence.ReachedD R D n := Proofs.divergence_iff ha hlc hD hs hd hln hl hc

theorem native_reached_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔ ReachedNativeD src n := Proofs.native_reached_iff ha hlc hD hs hd hln hl hc

theorem finite_run_iff (r : NativeResult) :
    (∃ d, Steps src (NoStart.initial (CallSequence.prepared n)) d ∧ d.code = result r) ↔
    ∃ nt, Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r := Proofs.finite_run_iff r

theorem native_behaviour_cases (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (CallSequence.prepared n)) ↔
      ((∃ t, CallSequence.Outcome R n t .trap) ∧ b = .traps) ∨
      ((∃ t, CallSequence.Outcome R n t (.values [])) ∧ b = .returns []) ∨
      (CallDivergence.ReachedD R D n ∧ b = .diverges) := Proofs.native_behaviour_cases ha hlc hD hs hd hln hl hc b

theorem observation_iff (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (CallSequence.prepared n)) ↔
      Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec host (CallSequence.entry n) := Proofs.observation_iff ha hlc hD hs hd hln hl hc b

theorem observations (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (CallSequence.prepared n))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host (CallSequence.entry n) := Proofs.observations ha hlc hD hs hd hln hl hc

theorem instantiated_observations (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) {c : Silmaril.Wasm.Execution.Core.Config Unit}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host HostTransport.coreStore (CallSequence.source n) [.func 0] c) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (CallSequence.prepared n))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host c := Proofs.instantiated_observations ha hlc hD hs hd hln hl hc hi

theorem runtime_history_erase (reply : Nat → NativeResult) (D : Nat → Prop) {n k : Nat} {p : Values} {s : NativeStore}
    (hp : History (runtimeHost reply D) n k p s) : History (CallNative.runtimeHost reply) n k p s := Proofs.runtime_history_erase reply D hp

theorem runtime_history_include (reply : Nat → NativeResult) (D : Nat → Prop) {n k : Nat} {p : Values} {s : NativeStore}
    (hp : History (CallNative.runtimeHost reply) n k p s) : History (runtimeHost reply D) n k p s := Proofs.runtime_history_include reply D hp

theorem runtime_lookup (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) : Lookup (runtimeHost reply D) n := Proofs.runtime_lookup reply D n

theorem runtime_reply_lift (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    ReplyLift (runtimeHost reply D) (CallNative.coreReplies reply) n := Proofs.runtime_reply_lift reply D n

theorem runtime_D_lift (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    DLift (runtimeHost reply D) (CallNative.coreReplies reply) (fun s => D s.globals.length) n := Proofs.runtime_D_lift reply D n

theorem runtime_compatible (reply : Nat → NativeResult) (D : Nat → Prop) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply D) (runtimeHost reply D) := Proofs.runtime_compatible reply D

theorem core_compatible (reply : Nat → NativeResult) (D : Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply D) (coreHost reply D) := Proofs.core_compatible reply D

theorem runtime_divergence_iff (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    InstantiationDiverges (runtimeHost reply D) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔
    CallDivergence.ReachedD (CallNative.coreReplies reply) (fun s => D s.globals.length) n := Proofs.runtime_divergence_iff reply D n

theorem runtime_observations (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSequence.prepared n))) =
    Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSequence.entry n) := Proofs.runtime_observations reply D n

theorem runtime_behaviour_cases (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSequence.prepared n)) ↔
      ((∃ t, CallSequence.Outcome (CallNative.coreReplies reply) n t .trap) ∧ b = .traps) ∨
      ((∃ t, CallSequence.Outcome (CallNative.coreReplies reply) n t (.values [])) ∧ b = .returns []) ∨
      (CallDivergence.ReachedD (CallNative.coreReplies reply) (fun s => D s.globals.length) n ∧ b = .diverges) := Proofs.runtime_behaviour_cases reply D n b

theorem count_success (D : Nat → Prop) (n : Nat) :
    Instantiation (runtimeHost CallNative.emptyReply D) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      ((CallNative.bump^[n]) (CallSequence.prepared n).store) (CallSequence.prepared n).module (.values []) := Proofs.count_success D n

theorem third_empty_divergence : InstantiationDiverges (runtimeHost CallNative.emptyReply (fun k => k = 2))
    HostTransport.nativeStore (CallSequence.sourceModule 3) [.func ⟨0⟩] := Proofs.third_empty_divergence

theorem third_word_divergence : InstantiationDiverges (runtimeHost CallNative.wordReply (fun k => k = 2))
    HostTransport.nativeStore (CallSequence.sourceModule 3) [.func ⟨0⟩] := Proofs.third_word_divergence

theorem final_D_no_divergence (n : Nat) : ¬ InstantiationDiverges
    (runtimeHost CallNative.emptyReply (fun k => k = n)) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] := Proofs.final_D_no_divergence n

theorem post_trap_no_divergence (n : Nat) : ¬ InstantiationDiverges
    (runtimeHost CallNative.thirdTrapReply (fun k => k = 3)) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] := Proofs.post_trap_no_divergence n

theorem third_trap_success (D : Nat → Prop) (k : Nat) :
    Instantiation (runtimeHost CallNative.thirdTrapReply D) HostTransport.nativeStore (CallSequence.sourceModule (k+3)) [.func ⟨0⟩]
      (CallNative.bump (CallNative.bump (CallNative.bump (CallSequence.prepared (k+3)).store))) (CallSequence.prepared (k+3)).module .trap := Proofs.third_trap_success D k

theorem runtime_observation_iff (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost reply D) (NoStart.initial (CallSequence.prepared n)) ↔
    Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec (coreHost reply D) (CallSequence.entry n) := Proofs.runtime_observation_iff reply D n b

theorem mixed_observations (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.emptyReply (fun k => k = 2)) (NoStart.initial (CallSequence.prepared 3)) ↔
      b = .returns [] ∨ b = .diverges := Proofs.mixed_observations b

theorem final_D_observations (n : Nat) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.emptyReply (fun k => k = n)) (NoStart.initial (CallSequence.prepared n)) ↔
      b = .returns [] := Proofs.final_D_observations n b

theorem post_trap_observations (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.thirdTrapReply (fun k => k = 3)) (NoStart.initial (CallSequence.prepared 4)) ↔
      b = .traps := Proofs.post_trap_observations b

theorem word_third_observations (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeHost CallNative.wordReply (fun k => k = 2)) (NoStart.initial (CallSequence.prepared 3)) ↔
      b = .diverges := Proofs.word_third_observations b

end Silmaril.Wasm.V1.SOS.NativeDivergence
