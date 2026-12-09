module
public import Silmaril.Wasm.V1.SOS.CallerPolicy.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallerPolicy
import Silmaril.Proofs.Wasm.V1.SOS.CallerPolicyInstances

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerPolicy
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {R : Replies} {D : Prop}

theorem callout_step_iff (ha : Adequate host R D) (d : Config Unit) :
    Step .spec host (HostTransport.callout CallerTransport.store CallerTransport.frame) d ↔
      (∃ t q, R q t ∧ d = ⟨t, CallerTransport.frame, q.toCore.toAdmin⟩) ∨
      (D ∧ d = HostTransport.callout CallerTransport.store CallerTransport.frame) := Proofs.callout_step_iff ha d

theorem host_step_iff (ha : Adequate host R D) (d : Config Unit) :
    Step .spec host (config .host) d ↔
      (∃ t q, R q t ∧ d = config (.label t q)) ∨ (D ∧ d = config .host) := Proofs.host_step_iff ha d

theorem label_successor {t : Store Unit} {r : NativeResult} {d : Config Unit}
    (h : Step .spec host (config (.label t r)) d) : d = config (.frame t r) := Proofs.label_successor h

theorem frame_step_iff (t : Store Unit) (r : NativeResult) (d : Config Unit) :
    Step .spec host (config (.frame t r)) d ↔ CallerStart.VoidResult r ∧ d = config (.done t r) := Proofs.frame_step_iff t r d

theorem next (ha : Adequate host R D) {p : Phase} {d : Config Unit}
    (h : Step .spec host (config p) d) :
    ∃ q, d = config q ∧ (Admitted R p → Admitted R q) ∧ (rank q < rank p ∨ D) := Proofs.next ha h

theorem reachable (ha : Adequate host R D) {c : Config Unit}
    (h : Steps .spec host (config .start) c) : ∃ p, c = config p ∧ Admitted R p := Proofs.reachable ha h

theorem no_divergence (ha : Adequate host R D) (hn : ¬ D) (p : Phase) : ¬ Diverges .spec host (config p) := Proofs.no_divergence ha hn p

theorem prefix_trace (host : HostSemantics Unit) : Steps .spec host (config .start) (config .host) := Proofs.prefix_trace host

theorem divergence_iff (ha : Adequate host R D) : Diverges .spec host (config .start) ↔ D := Proofs.divergence_iff ha

theorem raw_trace (ha : Adequate host R D) (t : Store Unit) (r : NativeResult) (hr : R r t) :
    Steps .spec host (config .start) (config (.frame t r)) := Proofs.raw_trace ha t r hr

theorem result_phase {p : Phase} {res : Result} (hc : (config p).code = res.toAdmin) :
    ∃ t r, p = .done t r ∧ res = r.toCore := Proofs.result_phase hc

theorem finishes_iff (ha : Adequate host R D) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (config .start) d res ↔
      ∃ t r, R r t ∧ CallerStart.VoidResult r ∧ d = config (.done t r) ∧ res = r.toCore := Proofs.finishes_iff ha d res

theorem behaviour_iff (ha : Adequate host R D) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (config .start) ↔
      (∃ t r, R r t ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := Proofs.behaviour_iff ha b

theorem frame_blocked_iff (t : Store Unit) (r : NativeResult) :
    (∀ d, ¬ Step .spec host (config (.frame t r)) d) ↔ ¬ CallerStart.VoidResult r := Proofs.frame_blocked_iff t r

theorem host_blocked_iff (ha : Adequate host R D) :
    (∀ d, ¬ Step .spec host (config .host) d) ↔ (∀ t r, ¬ R r t) ∧ ¬ D := Proofs.host_blocked_iff ha

theorem no_frame_blocks_iff :
    (∀ t r, R r t → ∃ d, Step .spec host (config (.frame t r)) d) ↔
      ∀ t r, R r t → CallerStart.VoidResult r := Proofs.no_frame_blocks_iff

theorem instantiated_finishes_iff (ha : Adequate host R D) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, R r t ∧ CallerStart.VoidResult r ∧ d = config (.done t r) ∧ res = r.toCore := Proofs.instantiated_finishes_iff ha hc d res

theorem instantiated_behaviours (ha : Adequate host R D) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c) :
    behavioursOf .spec host c =
      {b | (∃ t r, R r t ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D)} := Proofs.instantiated_behaviours ha hc

theorem instantiated_divergence_iff (ha : Adequate host R D) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c) : Diverges .spec host c ↔ D := Proofs.instantiated_divergence_iff ha hc

theorem projected_finish (ha : Adequate host R D) {N : NativeReplies} (hs : ReplySound R N)
    {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c)
    (hf : Entry.Finishes .spec host c d res) :
    ∃ n r, N r n ∧ CallerStart.VoidResult r ∧ StoreRel n d.store ∧
      d.frame = CallerTransport.frame ∧ res = r.toCore := Proofs.projected_finish ha hs hc hf

theorem transported_return {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} {N : NativeReplies}
    (hn : NativeAdequate src N D)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (n : V1.Execution.Store Unit) (r : NativeResult) (hr : N r n) (hv : CallerStart.VoidResult r) :
    ∃ c d, Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec host c d r.toCore ∧ StoreRel n d.store := Proofs.transported_return hn hl hc n r hr hv

theorem native_result_iff (ha : Adequate host R D) {N : NativeReplies}
    {src : V1.Execution.HostSemantics Unit} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    (hn : NativeAdequate src N D) (hs : ReplySound R N)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (res : Result) :
    (∃ d, Entry.Finishes .spec host (config .start) d res) ↔
      ∃ n r, V1.Execution.Instantiation src HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        n (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r ∧ res = r.toCore := Proofs.native_result_iff ha hn hs hl hc res

theorem native_divergence_iff (ha : Adequate host R D) {N : NativeReplies}
    {src : V1.Execution.HostSemantics Unit} (hn : NativeAdequate src N D) :
    Diverges .spec host (config .start) ↔ V1.Execution.InstantiationDiverges src HostTransport.nativeStore
      CallerStart.sourceModule [.func ⟨0⟩] := Proofs.native_divergence_iff ha hn

theorem post_reply_step (t : Store Unit) (r : NativeResult) {p : Phase} {d : Config Unit}
    (hp : p = .label t r ∨ p = .frame t r ∨ p = .done t r) (h : Step .spec host (config p) d) :
    d.store = t ∧ d.frame = CallerTransport.frame ∧ (d = config (.frame t r) ∨ d = config (.done t r)) := Proofs.post_reply_step t r hp h

theorem post_reply_no_divergence (t : Store Unit) (r : NativeResult) {p : Phase}
    (hp : p = .label t r ∨ p = .frame t r ∨ p = .done t r) : ¬ Diverges .spec host (config p) := Proofs.post_reply_no_divergence t r hp

theorem allowed_post_preserves {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} {N : NativeReplies}
    (hn : NativeAdequate src N D)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (n : V1.Execution.Store Unit) (r : NativeResult) (hr : N r n) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (n.mapCode V1.Func.toLime) ∧
      Silmaril.Wasm.Lime1.Execution.StoreExt (CallerTransport.prepared.store.mapCode V1.Func.toLime)
        (n.mapCode V1.Func.toLime) := Proofs.allowed_post_preserves hn hl hc n r hr

theorem transported_divergence {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} {N : NativeReplies}
    (hn : NativeAdequate src N D)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (hd : D) :
    ∃ c, Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c ∧ Diverges .spec host c := Proofs.transported_divergence hn hl hc hd

theorem terminal_cases (ha : Adequate host R D) {c : Config Unit}
    (hr : Steps .spec host (config .start) c) (ht : ∀ d, ¬ Step .spec host c d) :
    (c = config .host ∧ (∀ t r, ¬ R r t) ∧ ¬ D) ∨
    (∃ t r, R r t ∧ ¬ CallerStart.VoidResult r ∧ c = config (.frame t r)) ∨
    (∃ t r, R r t ∧ CallerStart.VoidResult r ∧ c = config (.done t r)) := Proofs.terminal_cases ha hr ht

theorem unchanged_adequate (Q : NativeResult → Prop) (D : Prop) :
    Adequate (HostTransport.coreHost Q D) (unchangedReplies Q) D := Proofs.unchanged_adequate Q D

theorem unchanged_native_adequate (Q : NativeResult → Prop) (D : Prop) :
    NativeAdequate (HostTransport.runtimeHost Q D) (unchangedNative Q) D := Proofs.unchanged_native_adequate Q D

theorem unchanged_sound (Q : NativeResult → Prop) : ReplySound (unchangedReplies Q) (unchangedNative Q) := Proofs.unchanged_sound Q

theorem added_adequate (A D : Prop) : Adequate (HostMutation.coreHost A D) (addedReplies A) D := Proofs.added_adequate A D

theorem added_native_adequate (A D : Prop) : NativeAdequate (HostMutation.runtimeHost A D) (addedNative A) D := Proofs.added_native_adequate A D

theorem added_sound (A : Prop) : ReplySound (addedReplies A) (addedNative A) := Proofs.added_sound A

theorem mixed_adequate (D : Prop) : Adequate (mixedCore D) mixedReplies D := Proofs.mixed_adequate D

theorem mixed_native_adequate (D : Prop) : NativeAdequate (mixedRuntime D) mixedNative D := Proofs.mixed_native_adequate D

theorem mixed_sound : ReplySound mixedReplies mixedNative := Proofs.mixed_sound

theorem mixed_lime_compatible (D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime (mixedRuntime D) (mixedRuntime D) := Proofs.mixed_lime_compatible D

theorem mixed_core_compatible (D : Prop) : Silmaril.Wasm.Lime1.Execution.HostCompatible (mixedRuntime D) (mixedCore D) := Proofs.mixed_core_compatible D

/-- Exact classification at any chosen store projection; no uniqueness/injectivity assumption. -/
theorem projected_finishes_iff (ha : Adequate host R D) {X : Type} (project : Store Unit → X)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c)
    (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, R r t ∧ CallerStart.VoidResult r ∧ project t = x ∧ res = r.toCore :=
  Proofs.projected_finishes_iff ha project hc x res

end Silmaril.Wasm.V1.SOS.CallerPolicy
