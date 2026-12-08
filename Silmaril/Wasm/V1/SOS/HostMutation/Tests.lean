module
public import Silmaril.Wasm.V1.SOS.HostMutation.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostMutation
open Silmaril.Wasm.Execution.Core

example : CallerTransport.prepared.store.globals = [] ∧ after.globals = [global] ∧
    after.funcs = CallerTransport.prepared.store.funcs := ⟨rfl, rfl, rfl⟩
example : global.toCore.type.mutability = .var := rfl
example {H : Type} (s : Store H) : ValOk s global.toCore.value global.toCore.type.type := global_typed s
example : Silmaril.Wasm.Lime1.Execution.StoreWF (after.mapCode V1.Func.toLime) := mutated_wf
example : Silmaril.Wasm.Lime1.Execution.StoreExt
    (CallerTransport.prepared.store.mapCode V1.Func.toLime) (after.mapCode V1.Func.toLime) := actual_frontier

-- One real native reply and both actual instantiation adapters, not a synthetic comparison.
example : V1.Execution.Instantiation (runtimeHost True False) HostTransport.nativeStore CallerStart.sourceModule
    [.func ⟨0⟩] after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap := (native_iff _ _).mpr trivial
example : ∃ c d, Instantiate .spec (coreHost True False) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Entry.Finishes .spec (coreHost True False) c d .trap ∧
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (after.mapCode V1.Func.toLime).toCore :=
  transported _ _ trivial
example : ∃ c d, Instantiate .spec (coreHost True False) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Entry.Finishes .spec (coreHost True False) c d .trap ∧
    Behaviour.traps ∈ behavioursOf .spec (coreHost True False) c ∧
    projection d.store = [(.var, global.value.toCore)] ∧ d.store.funcs.length = 2 ∧
    d.store ≠ CallerTransport.store := by
  obtain ⟨c, d, hi, hf, hb, hp, hn⟩ := public_result True False trivial
  exact ⟨c, d, hi, hf, hb, hp, hn, mutation_nontrivial hp⟩
example {c : Config Unit} (hc : Instantiate .spec (coreHost True False) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    (∃ d, Entry.Finishes .spec (coreHost True False) c d .trap) ↔
      V1.Execution.Instantiation (runtimeHost True False) HostTransport.nativeStore CallerStart.sourceModule
        [.func ⟨0⟩] after (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) .trap := instantiated_native_reflection _ _ hc

-- Absent response: admission still exists, parked call is blocked, observation set empty.
example : Instantiate .spec (coreHost False False) HostTransport.coreStore CallerTransport.source [.func 0] CallerTransport.entry :=
  CallerTransport.exists_entry _
example : Steps .spec (coreHost False False) CallerTransport.entry (CallerTransport.config .host) := host_reached _ _
example : ∀ d, ¬ Step .spec (coreHost False False) (CallerTransport.config .host) d := no_response_blocked
example : behavioursOf .spec (coreHost False False) CallerTransport.entry = ∅ := by
  rw [no_reply_behaviours False (CallerTransport.exists_entry _)]
  ext b; simp
example : ¬ Diverges .spec (coreHost False False) CallerTransport.entry := by
  rw [no_reply_host False False id, CallerTransport.divergence_iff]
  exact id
example : ∃ c, Instantiate .spec (coreHost False True) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Diverges .spec (coreHost False True) c := transported_divergence _ _ trivial
example : behavioursOf .spec (coreHost False True) CallerTransport.entry = {Behaviour.diverges} := by
  rw [no_reply_behaviours True (CallerTransport.exists_entry _)]
  ext b; simp

-- Explicit divergence can coexist with the real store-changing return.
example : Step .spec (coreHost True True) (CallerTransport.config .host) (CallerTransport.config .host) :=
  divergence_self_step _ _ trivial
example : (∃ c d, Instantiate .spec (coreHost True True) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Entry.Finishes .spec (coreHost True True) c d .trap ∧
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (after.mapCode V1.Func.toLime).toCore) ∧
    (∃ c, Instantiate .spec (coreHost True True) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Diverges .spec (coreHost True True) c) := ⟨transported _ _ trivial, transported_divergence _ _ trivial⟩

-- Contrast at the actual allocated two-function store: destroying the store remains incompatible.
example (target : HostSemantics Unit) : ¬ Silmaril.Wasm.Lime1.Execution.HostCompatible
    (fun _ _ _ out => out = .returned {} .trap) target := by
  intro hc
  have hp := hc.1 () (CallerTransport.prepared.store.mapCode V1.Func.toLime) [] {} .trap rfl allocated_wf
  obtain ⟨fi, hf, _⟩ := hp.2 0 (.host ⟨[], []⟩ ()) rfl
  cases hf

#print axioms allocated_wf
#print axioms wf
#print axioms frontier
#print axioms erase_change
#print axioms change_square
#print axioms lime_compatible
#print axioms core_compatible
#print axioms native_iff
#print axioms transported
#print axioms projection_erase
#print axioms projected
#print axioms no_reply_host
#print axioms finite_requires_reply
#print axioms native_reflection
#print axioms transported_divergence
#print axioms global_typed
#print axioms mutated_wf
#print axioms actual_frontier
#print axioms core_return_iff
#print axioms native_return_iff
#print axioms instantiated_native_reflection
#print axioms public_result
#print axioms no_reply_behaviours
#print axioms no_response_blocked
#print axioms divergence_self_step
#print axioms mutation_nontrivial
#print axioms host_reached
end Silmaril.Wasm.V1.SOS.HostMutation
