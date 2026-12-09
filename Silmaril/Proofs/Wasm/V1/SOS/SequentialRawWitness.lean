module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Defs
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRaw
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawNative
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawInstances
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
open Silmaril.Wasm.Execution.Core

 theorem native_countertrace (p : Values) (q : NativeResult) :
    V1.Execution.Steps (runtimeHost p True True false q False False) (NoStart.initial prepared)
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (appendResult p q))) :=
  native_raw_two _ p nativeChanged nativeChanged q ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨rfl, rfl, rfl, trivial⟩

 theorem core_countertrace (p : Values) (q : NativeResult) :
    Steps .spec (coreHost p True True false q False False) (config .start)
      (config (.frame changed (appendResult p q))) :=
  raw_trace (adequate p True True false q False False) changed (appendResult p q)
    (.inr ⟨p, changed, q, ⟨trivial, rfl, rfl, rfl⟩, ⟨trivial, rfl, rfl⟩, rfl⟩)

 theorem native_trap (p : Values) : V1.Execution.Instantiation (runtimeHost p True True false .trap False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] nativeChanged prepared.module .trap :=
  native_two _ p nativeChanged nativeChanged .trap ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨rfl, rfl, rfl, trivial⟩ trivial

 theorem transported_trap (p : Values) : ∃ c d,
    Instantiate .spec (coreHost p True True false .trap False False) HostTransport.coreStore source [.func 0] c ∧
    Entry.Finishes .spec (coreHost p True True false .trap False False) c d .trap ∧
    Behaviour.traps ∈ behavioursOf .spec (coreHost p True True false .trap False False) c ∧
    CallerPolicy.StoreRel nativeChanged d.store ∧ HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] := by
  obtain ⟨c, d, hi, hp, ho, hs, _⟩ := ((native_trap p).toLime (lime_compatible p True True false .trap False False)).toCore
    (core_compatible p True True false .trap False False) SequentialStart.bounds
  have hg := congrArg HostMutation.projection hs
  rw [HostMutation.projection_erase] at hg
  exact ⟨c, d, hi, ⟨hp, ho⟩, mem_behavioursOf hp ho, hs, hg⟩

 theorem initial_related : Transport.CoreRelated (NoStart.initial prepared) (config .invoke) := by
  refine ⟨rfl, SequentialStart.allocated_wf, ?_, ?_⟩
  · change Silmaril.Wasm.Lime1.Execution.ModWF (prepared.store.mapCode V1.Func.toLime) prepared.module
    simp [Silmaril.Wasm.Lime1.Execution.ModWF, prepared, SequentialStart.prepared,
      CallerStart.prepared, CallerStart.instanceFor, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]
  · change 1 < 2 ∧ True
    decide

 theorem transported_countertrace (p : Values) (q : NativeResult) : ∃ c d,
    Instantiate .spec (coreHost p True True false q False False) HostTransport.coreStore source [.func 0] c ∧
    Steps .spec (coreHost p True True false q False False) c d ∧
    Transport.CoreRelated (CallerStart.config HostTransport.nativeStore ⟨0⟩
      (.frameResult nativeChanged (appendResult p q))) d := by
  obtain ⟨d, hd, hr⟩ := Transport.steps_core (lime_compatible p True True false q False False)
    (core_compatible p True True false q False False) (native_countertrace p q) initial_related
  have hs : Step .spec (coreHost p True True false q False False) (config .start) (config .invoke) :=
    .call (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ prepared.module SequentialStart.function.toLime)) rfl rfl
  exact ⟨config .start, d, SequentialStart.exists_entry _, (Relation.ReflTransGen.single hs).trans hd, hr⟩

 theorem transported_second_divergence (p : Values) : ∃ c,
    Instantiate .spec (coreHost p True False false (.values []) False True) HostTransport.coreStore source [.func 0] c ∧
    Diverges .spec (coreHost p True False false (.values []) False True) c := by
  have hn := native_second_divergence (runtimeHost p True False false (.values []) False True) p nativeChanged
    ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨rfl, trivial⟩
  exact (V1.Execution.instantiationDiverges_toLime (lime_compatible p True False false (.values []) False True) hn).toCore
    (core_compatible p True False false (.values []) False True) SequentialStart.bounds

 theorem values_second_observations (p q : Values) :
    behavioursOf .spec (coreHost p True True false (.values q) False False) (config .start) =
      {b | p = [] ∧ q = [] ∧ b = Behaviour.returns []} := by
  ext b
  cases p <;> cases q <;>
    simp [behaviour_iff (adequate _ True True false _ False False), Returned, firstSuccess, firstTrap,
      SequentialStart.firstTrap, secondReply, SequentialStart.secondReply, Divergent, appendResult,
      CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]

 theorem trap_second_observations (p : Values) :
    behavioursOf .spec (coreHost p True True false .trap False False) (config .start) = {Behaviour.traps} := by
  ext b
  simp [behaviour_iff (adequate p True True false .trap False False), Returned, firstSuccess, firstTrap,
    SequentialStart.firstTrap, secondReply, SequentialStart.secondReply, Divergent, appendResult,
    CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]

 theorem values_second_no_native (p q : Values) (hne : p ++ q ≠ []) :
    ¬ ∃ n r, V1.Execution.Instantiation (runtimeHost p True True false (.values q) False False)
      HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r := by
  rintro ⟨n, r, hn⟩
  obtain ⟨c, d, hi, hp, ho, _, _⟩ := (hn.toLime (lime_compatible p True True false (.values q) False False)).toCore
    (core_compatible p True True false (.values q) False False) SequentialStart.bounds
  have hb := mem_behavioursOf hp ho
  rw [SequentialStart.instantiate_inv hi] at hb
  change r.toCore.toBehaviour ∈ behavioursOf .spec (coreHost p True True false (.values q) False False) (config .start) at hb
  rw [values_second_observations] at hb
  exact hne (by rw [hb.1, hb.2.1]; rfl)
end Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
