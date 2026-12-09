module
public import Silmaril.Wasm.V1.SOS.MutationClassification.Defs
import Silmaril.Proofs.Wasm.V1.SOS.MutationClassification

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.MutationClassification
open Silmaril.Wasm.Execution.Core
open HostMutation (coreHost)

theorem callout_step_iff (A D : Prop) (d : Config Unit) :
    Step .spec (coreHost A D) (HostTransport.callout CallerTransport.store CallerTransport.frame) d ↔
      (A ∧ d = ⟨after, CallerTransport.frame, [.trap]⟩) ∨
      (D ∧ d = HostTransport.callout CallerTransport.store CallerTransport.frame) := Proofs.callout_step_iff A D d

theorem host_step_iff (A D : Prop) (d : Config Unit) :
    Step .spec (coreHost A D) (config .host) d ↔ (A ∧ d = config .label) ∨ (D ∧ d = config .host) := Proofs.host_step_iff A D d

theorem label_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .label) d) : d = config .frame := Proofs.label_successor h

theorem frame_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .frame) d) : d = config .done := Proofs.frame_successor h

theorem next (A D : Prop) {p : Phase} {d : Config Unit}
    (h : Step .spec (coreHost A D) (config p) d) :
    ∃ q, d = config q ∧ (Admitted A p → Admitted A q) ∧ (rank q < rank p ∨ D) := Proofs.next A D h

theorem reachable (A D : Prop) {c : Config Unit}
    (h : Steps .spec (coreHost A D) (config .start) c) : ∃ p, c = config p ∧ Admitted A p := Proofs.reachable A D h

theorem no_divergence (A D : Prop) (hn : ¬ D) (p : Phase) : ¬ Diverges .spec (coreHost A D) (config p) := Proofs.no_divergence A D hn p

theorem divergence_iff (A D : Prop) : Diverges .spec (coreHost A D) (config .start) ↔ D := Proofs.divergence_iff A D

theorem result_phase {p : Phase} {res : Result} (hc : (config p).code = res.toAdmin) :
    p = .done ∧ res = .trap := Proofs.result_phase hc

theorem finishes_only (A D : Prop) {d : Config Unit} {res : Result}
    (h : Entry.Finishes .spec (coreHost A D) (config .start) d res) :
    A ∧ d = config .done ∧ res = .trap := Proofs.finishes_only A D h

theorem finishes_iff (A D : Prop) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec (coreHost A D) (config .start) d res ↔ A ∧ d = config .done ∧ res = .trap := Proofs.finishes_iff A D d res

theorem behaviour_iff (A D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost A D) (config .start) ↔
      (b = .traps ∧ A) ∨ (b = .diverges ∧ D) := Proofs.behaviour_iff A D b

theorem post_reply_step {host : HostSemantics Unit} {p : Phase} {d : Config Unit}
    (hp : p = .label ∨ p = .frame ∨ p = .done) (h : Step .spec host (config p) d) :
    d.store = after ∧ d.frame = CallerTransport.frame ∧ (d = config .frame ∨ d = config .done) := Proofs.post_reply_step hp h

theorem instantiated_finishes_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c)
    (d : Config Unit) (res : Result) :
    Entry.Finishes .spec (coreHost A D) c d res ↔ A ∧ d = config .done ∧ res = .trap := Proofs.instantiated_finishes_iff A D hc d res

theorem instantiated_projection (A D : Prop) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c)
    (hf : Entry.Finishes .spec (coreHost A D) c d res) :
    A ∧ res = .trap ∧ d.store = after ∧ d.frame = CallerTransport.frame ∧
      HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] ∧
      d.store.funcs.length = 2 ∧ d.store ≠ CallerTransport.store := Proofs.instantiated_projection A D hc hf

theorem instantiated_divergence_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    Diverges .spec (coreHost A D) c ↔ D := Proofs.instantiated_divergence_iff A D hc

theorem instantiated_behaviours (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    behavioursOf .spec (coreHost A D) c = {b | (b = .traps ∧ A) ∨ (b = .diverges ∧ D)} := Proofs.instantiated_behaviours A D hc

theorem native_result_iff (A D : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost A D) (config .start) d res) ↔
      ∃ r, V1.Execution.Instantiation (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] HostMutation.after
        (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r ∧ res = r.toCore := Proofs.native_result_iff A D res

theorem native_divergence_iff (A D : Prop) :
    Diverges .spec (coreHost A D) (config .start) ↔
      V1.Execution.InstantiationDiverges (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] := Proofs.native_divergence_iff A D

theorem host_blocked_iff (A D : Prop) :
    (∀ d, ¬ Step .spec (coreHost A D) (config .host) d) ↔ ¬ A ∧ ¬ D := Proofs.host_blocked_iff A D

theorem instantiated_native_result_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost A D) c d res) ↔
      ∃ r, V1.Execution.Instantiation (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] HostMutation.after
        (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r ∧ res = r.toCore := Proofs.instantiated_native_result_iff A D hc res

theorem instantiated_native_divergence_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    Diverges .spec (coreHost A D) c ↔
      V1.Execution.InstantiationDiverges (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] := Proofs.instantiated_native_divergence_iff A D hc

/-- Even with D enabled, the returned global-changing reply cannot diverge during cleanup. -/
theorem post_reply_no_divergence (A D : Prop) {p : Phase}
    (hp : p = .label ∨ p = .frame ∨ p = .done) : ¬ Diverges .spec (coreHost A D) (config p) :=
  Proofs.post_reply_no_divergence A D hp

end Silmaril.Wasm.V1.SOS.MutationClassification
