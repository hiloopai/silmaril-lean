module
public import Silmaril.Wasm.V1.SOS.HostMutation.Defs
import Silmaril.Proofs.Wasm.V1.SOS.HostMutation

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostMutation
open Silmaril.Wasm.Execution.Core

theorem allocated_wf : Silmaril.Wasm.Lime1.Execution.StoreWF
    (CallerTransport.prepared.store.mapCode V1.Func.toLime) := Proofs.allocated_wf

theorem wf (s : Silmaril.Wasm.Lime1.Execution.Store Unit)
    (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) : Silmaril.Wasm.Lime1.Execution.StoreWF (change s) := Proofs.wf s h

theorem frontier (s : Silmaril.Wasm.Lime1.Execution.Store Unit) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (change s) := Proofs.frontier s

theorem erase_change {H : Type} (s : Store H) :
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase (coreChange s) =
      coreChange (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase s) := Proofs.erase_change s

theorem change_square {H : Type} (s : Silmaril.Wasm.Lime1.Execution.Store H) :
    (change s).toCore = coreChange s.toCore := Proofs.change_square s

theorem lime_compatible (A D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost A D) (runtimeHost A D) := Proofs.lime_compatible A D

theorem core_compatible (A D : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost A D) (coreHost A D) := Proofs.core_compatible A D

theorem native_iff (A D : Prop) :
    V1.Execution.Instantiation (runtimeHost A D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
      after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap ↔ A := Proofs.native_iff A D

theorem transported (A D : Prop) (hA : A) :
    ∃ c d, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec (coreHost A D) c d .trap ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (after.mapCode V1.Func.toLime).toCore := Proofs.transported A D hA

theorem projection_erase {H : Type} (s : Store H) :
    projection (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase s) = projection s := Proofs.projection_erase s

theorem projected (A D : Prop) (hA : A) :
    ∃ c d, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec (coreHost A D) c d .trap ∧
      projection d.store = [(.var, global.value.toCore)] ∧ d.store.funcs.length = 2 := Proofs.projected A D hA

theorem no_reply_host (A D : Prop) (hn : ¬ A) : coreHost A D = HostTransport.coreHost (fun _ => False) D := Proofs.no_reply_host A D hn

theorem finite_requires_reply (A D : Prop) {d : Config Unit} {res : Result}
    (h : Entry.Finishes .spec (coreHost A D) CallerTransport.entry d res) : A := Proofs.finite_requires_reply A D h

theorem native_reflection (A D : Prop) :
    (∃ d, Entry.Finishes .spec (coreHost A D) CallerTransport.entry d .trap) ↔
      V1.Execution.Instantiation (runtimeHost A D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap := Proofs.native_reflection A D

theorem transported_divergence (A D : Prop) (hd : D) :
    ∃ c, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Diverges .spec (coreHost A D) c := Proofs.transported_divergence A D hd

theorem global_typed {H : Type} (s : Store H) : ValOk s global.toCore.value global.toCore.type.type := Proofs.global_typed s

theorem mutated_wf : Silmaril.Wasm.Lime1.Execution.StoreWF (after.mapCode V1.Func.toLime) := Proofs.mutated_wf

theorem actual_frontier : Silmaril.Wasm.Lime1.Execution.StoreExt
    (CallerTransport.prepared.store.mapCode V1.Func.toLime) (after.mapCode V1.Func.toLime) := Proofs.actual_frontier

theorem core_return_iff (A D : Prop) (s t : Store Unit) (r : Result) :
    coreHost A D () s [] (.returned t r) ↔ t = coreChange s ∧ r = .trap ∧ A := Proofs.core_return_iff A D s t r

theorem native_return_iff (A D : Prop) (s t : V1.Execution.Store Unit) (r : Silmaril.Wasm.Execution.Runtime.Result) :
    runtimeHost A D () s [] (.returned t r) ↔ t = change s ∧ r = .trap ∧ A := Proofs.native_return_iff A D s t r

theorem instantiated_native_reflection (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    (∃ d, Entry.Finishes .spec (coreHost A D) c d .trap) ↔
      V1.Execution.Instantiation (runtimeHost A D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap := Proofs.instantiated_native_reflection A D hc

theorem public_result (A D : Prop) (ha : A) :
    ∃ c d, Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec (coreHost A D) c d .trap ∧
      Behaviour.traps ∈ behavioursOf .spec (coreHost A D) c ∧
      projection d.store = [(.var, global.value.toCore)] ∧ d.store.funcs.length = 2 := Proofs.public_result A D ha

theorem no_reply_behaviours (D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost False D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    behavioursOf .spec (coreHost False D) c = {b | b = Behaviour.diverges ∧ D} := Proofs.no_reply_behaviours D hc

theorem no_response_blocked : ∀ d, ¬ Step .spec (coreHost False False) (CallerTransport.config .host) d := Proofs.no_response_blocked

theorem divergence_self_step (A D : Prop) (hd : D) :
    Step .spec (coreHost A D) (CallerTransport.config .host) (CallerTransport.config .host) := Proofs.divergence_self_step A D hd

/-- The reached projection differs from the actual allocated pre-host store, not merely the pre-allocation input. -/
theorem mutation_nontrivial {s : Store Unit} (hp : projection s = [(.var, global.value.toCore)]) :
    s ≠ CallerTransport.store := Proofs.mutation_nontrivial hp

/-- Real prefix to the allocated-store host call, even when no response exists. -/
theorem host_reached (A D : Prop) :
    Steps .spec (coreHost A D) CallerTransport.entry (CallerTransport.config .host) := Proofs.host_reached A D

end Silmaril.Wasm.V1.SOS.HostMutation
