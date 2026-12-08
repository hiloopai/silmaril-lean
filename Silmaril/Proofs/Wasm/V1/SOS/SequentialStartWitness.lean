module
public import Silmaril.Proofs.Wasm.V1.SOS.SequentialStart
public import Silmaril.Proofs.Wasm.V1.SOS.SequentialStartInstances
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
open Silmaril.Wasm.Execution.Core

 theorem allocated_wf : Silmaril.Wasm.Lime1.Execution.StoreWF (prepared.store.mapCode V1.Func.toLime) := by
  constructor
  · intro i t m c hf
    rcases i with _ | (_ | i) <;>
      simp_all [prepared, HostTransport.nativeStore,
        Silmaril.Wasm.Execution.Runtime.Store.mapCode, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode,
        Silmaril.Wasm.Lime1.Execution.ModWF, CallerStart.instanceFor]
    rcases hf with ⟨rfl, rfl, rfl⟩
    simp
  · simp [prepared, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

 theorem changed_wf : Silmaril.Wasm.Lime1.Execution.StoreWF (nativeChanged.mapCode V1.Func.toLime) :=
  HostMutation.wf _ allocated_wf

 theorem changed_frontier : Silmaril.Wasm.Lime1.Execution.StoreExt (prepared.store.mapCode V1.Func.toLime)
    (nativeChanged.mapCode V1.Func.toLime) := HostMutation.frontier _

 theorem native_success : V1.Execution.Instantiation (runtimeHost True True false (.values []) False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] nativeChanged prepared.module (.values []) :=
  native_two _ nativeChanged nativeChanged (.values []) ⟨rfl, rfl, rfl, trivial⟩ rfl
    ⟨rfl, rfl, rfl, trivial⟩ rfl

 theorem transported_success : ∃ c d,
    Instantiate .spec (coreHost True True false (.values []) False False) HostTransport.coreStore source [.func 0] c ∧
    Entry.Finishes .spec (coreHost True True false (.values []) False False) c d (.values []) ∧
    Behaviour.returns [] ∈ behavioursOf .spec (coreHost True True false (.values []) False False) c ∧
    CallerPolicy.StoreRel nativeChanged d.store ∧ HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] := by
  obtain ⟨c, d, hi, hp, ho, hs, _⟩ := (native_success.toLime (lime_compatible True True false (.values []) False False)).toCore
    (core_compatible True True false (.values []) False False) bounds
  have hf : Entry.Finishes .spec (coreHost True True false (.values []) False False) c d (.values []) := ⟨hp, ho⟩
  have hg := congrArg HostMutation.projection hs
  rw [HostMutation.projection_erase] at hg
  exact ⟨c, d, hi, hf, mem_behavioursOf hp ho, hs, hg⟩

 theorem native_changed_seen : V1.Execution.Steps (runtimeHost True True false (.values []) False False)
    (NoStart.initial prepared) (nwrap nativeChanged [.invoke ⟨0⟩]) :=
  native_second_reached _ nativeChanged ⟨rfl, rfl, rfl, trivial⟩

 theorem core_changed_seen : Steps .spec (coreHost True True false (.values []) False False)
    (config .start) (config (.secondHost changed)) :=
  second_prefix (adequate True True false (.values []) False False) changed ⟨trivial, rfl, rfl⟩

 theorem native_raw_second (q : NativeResult) :
    V1.Execution.Steps (runtimeHost True True false q False False) (NoStart.initial prepared)
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged q)) := by
  have hs : V1.Execution.Step (runtimeHost True True false q False False)
      (nwrap nativeChanged [.invoke ⟨0⟩]) (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.labelResult nativeChanged q)) :=
    .frame (.label (.invokeHost _ _ _ ⟨0⟩ ⟨[], []⟩ () [] q rfl rfl ⟨rfl, rfl, rfl, trivial⟩) 0 []) 0 _
  have hl : V1.Execution.Step (runtimeHost True True false q False False)
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.labelResult nativeChanged q))
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged q)) := by
    cases q with
    | trap => exact .frame (.pure _ _ (.labelTrap 0 [])) 0 _
    | values vs => exact .frame (.pure _ _ (.labelDone 0 [] vs)) 0 _
  exact (native_second_reached _ nativeChanged ⟨rfl, rfl, rfl, trivial⟩).trans
    ((Relation.ReflTransGen.single hs).trans (Relation.ReflTransGen.single hl))

 theorem transported_second_divergence : ∃ c,
    Instantiate .spec (coreHost True False false (.values []) False True) HostTransport.coreStore source [.func 0] c ∧
    Diverges .spec (coreHost True False false (.values []) False True) c := by
  have hn := native_second_divergence (runtimeHost True False false (.values []) False True) nativeChanged
    ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨rfl, trivial⟩
  exact (V1.Execution.instantiationDiverges_toLime (lime_compatible True False false (.values []) False True) hn).toCore
    (core_compatible True False false (.values []) False True) bounds

 theorem raw_first_continues : Steps .spec
    (HostTransport.coreHost (fun r => r = .values [.int .i32 7]) False) (config .start)
    (wrap store [.plain (.intConst .i32 7), .ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]) := by
  let h := HostTransport.coreHost (fun r => r = .values [.int .i32 7]) False
  have h₁ : Step .spec h (config .firstHost) (wrap store [.plain (.intConst .i32 7), call]) :=
    .ctxtFrame (.ctxtLabel (.ctxtInstrs (vs := []) (rest := [call])
      (.callRefHost (r := (.values [.int .i32 7] : NativeResult).toCore) (vs := []) (ps := .nil) (rs := .nil)
        (fi := HostTransport.hostFunction) (by trivial) rfl
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
        ⟨rfl, rfl, .values [.int .i32 7], rfl, rfl⟩) (.inr (by decide))))
  have h₂ : Step .spec h (wrap store [.plain (.intConst .i32 7), call])
      (wrap store [.plain (.intConst .i32 7), .ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]) :=
    .ctxtFrame (.ctxtLabel (.ctxtInstrs (vs := [(.int .i32 7 : Silmaril.Wasm.Execution.Runtime.Value).toCore])
      (rest := []) (.call (a := 0) (fi := HostTransport.hostFunction) rfl rfl) (.inl (by decide))))
  exact (first_prefix h).trans ((Relation.ReflTransGen.single h₁).trans (Relation.ReflTransGen.single h₂))
end Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
