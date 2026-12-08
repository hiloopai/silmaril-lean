module
public import Silmaril.Wasm.V1.SOS.SequentialStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart
open Silmaril.Wasm.Execution.Core

example : function.body = [.call ⟨0⟩, .call ⟨0⟩] ∧ sourceModule.start = some ⟨1⟩ := ⟨rfl, rfl⟩
example : prepared.store.funcs.length = 2 ∧ prepared.store.globals = [] ∧
    nativeChanged.globals = [HostMutation.global] ∧ nativeChanged.funcs = prepared.store.funcs := ⟨rfl, rfl, rfl, rfl⟩
example : (config (.secondHost changed)).store = changed ∧ changed.globals = [HostMutation.global.toCore] := ⟨rfl, rfl⟩
example : V1.Execution.Steps (runtimeHost True True false (.values []) False False)
    (NoStart.initial prepared) (nativeWrap nativeChanged [.invoke ⟨0⟩]) := native_changed_seen
example : Steps .spec (coreHost True True false (.values []) False False)
    (config .start) (config (.secondHost changed)) := core_changed_seen
example : V1.Execution.Instantiation (runtimeHost True True false (.values []) False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] nativeChanged prepared.module (.values []) := native_success
example : ∃ c d, Instantiate .spec (coreHost True True false (.values []) False False) HostTransport.coreStore source [.func 0] c ∧
    Entry.Finishes .spec (coreHost True True false (.values []) False False) c d (.values []) ∧
    Behaviour.returns [] ∈ behavioursOf .spec (coreHost True True false (.values []) False False) c ∧
    CallerPolicy.StoreRel nativeChanged d.store ∧ HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] :=
  transported_success

-- Public observation controls are derived from exhaustive target classification.
example : behavioursOf .spec (coreHost True True false (.values []) False False) (config .start) = {Behaviour.returns []} := by
  ext b
  simp [behaviour_iff (adequate True True false (.values []) False False), Returned, firstTrap, firstSuccess,
    secondReply, Divergent, CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]
example : behavioursOf .spec (coreHost True True false .trap False False) (config .start) = {Behaviour.traps} := by
  ext b
  simp [behaviour_iff (adequate True True false .trap False False), Returned, firstTrap, firstSuccess,
    secondReply, Divergent, CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]
example : behavioursOf .spec (coreHost True True false (.values []) False True) (config .start) =
    {Behaviour.returns [], Behaviour.diverges} := by
  ext b
  simp [behaviour_iff (adequate True True false (.values []) False True), Returned, firstTrap, firstSuccess,
    secondReply, Divergent, CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]

-- An actual reachable SECOND-site divergence, via BOTH genuine adapters.
example : ∃ c, Instantiate .spec (coreHost True False false (.values []) False True) HostTransport.coreStore source [.func 0] c ∧
    Diverges .spec (coreHost True False false (.values []) False True) c := transported_second_divergence

-- First-site absence: module admitted, parked first call blocks. D1=true is UNREACHABLE.
example : Instantiate .spec (coreHost False True false .trap False True) HostTransport.coreStore source [.func 0] (config .start) := exists_entry _
example : ∀ d, ¬ Step .spec (coreHost False True false .trap False True) (config .firstHost) d := by
  apply (first_blocked_iff (adequate False True false .trap False True)).mpr
  simp [firstSuccess, firstTrap]
example : ¬ Diverges .spec (coreHost False True false .trap False True) (config .start) := by
  apply no_divergence (adequate False True false .trap False True)
  simp [Divergent, firstSuccess]
example : coreHost False True false .trap False True () changed [] .diverged := ⟨rfl, trivial⟩
example : behavioursOf .spec (coreHost False True false .trap False True) (config .start) = ∅ := by
  ext b
  simp [behaviour_iff (adequate False True false .trap False True), Returned, firstTrap, firstSuccess, Divergent]

-- Non-vacuous regression: F is inhabited, but D1 holds only at an UNREACHABLE second-site store.
example : (fun s : Store Unit => s.globals.isEmpty = true) store ∧
    (∃ s, firstSuccess True false s) ∧ ¬ firstSuccess True false store ∧
    ¬ Diverges .spec (coreHost True True false (.values []) False False) (config .start) := by
  refine ⟨rfl, ⟨changed, trivial, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, _, he⟩
    have hg := congrArg (fun s : Store Unit => s.globals.isEmpty) he
    cases hg
  · have old := adequate True True false (.values []) False False
    have ha : Adequate (coreHost True True false (.values []) False False)
        (firstSuccess True false) (firstTrap True false) (secondReply True (.values [])) False
        (fun s => s.globals.isEmpty = true) := by
      refine ⟨old.first, old.firstDiv, old.second, ?_, old.hostLookup⟩
      rintro s ⟨_, _, rfl⟩
      simpa only [show changed.globals.isEmpty = false from rfl, Bool.false_eq_true] using
        old.secondDiv changed ⟨trivial, rfl, rfl⟩
    apply no_divergence ha
    rintro (hd | ⟨s, ⟨_, _, rfl⟩, hd⟩)
    · exact hd
    · cases hd

-- Early trap removes the remaining call: even an enabled D1 is not program divergence.
example : V1.Execution.Instantiation (runtimeHost True False true (.values []) False True)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] nativeChanged prepared.module .trap :=
  native_early_trap _ _ ⟨rfl, rfl, rfl, trivial⟩
example : behavioursOf .spec (coreHost True False true (.values []) False True) (config .start) = {Behaviour.traps} := by
  ext b
  simp [behaviour_iff (adequate True False true (.values []) False True), Returned, firstTrap, firstSuccess,
    Divergent, CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]
example : ¬ Diverges .spec (coreHost True False true (.values []) False True) (config .start) := by
  apply no_divergence (adequate True False true (.values []) False True)
  simp [Divergent, firstSuccess]

-- First success, but no response at the actually reached second call.
example : ∀ d, ¬ Step .spec (coreHost True False false (.values []) False False) (config (.secondHost changed)) d := by
  apply (second_blocked_iff (adequate True False false (.values []) False False) changed ⟨trivial, rfl, rfl⟩).mpr
  simp [secondReply]

-- Raw SECOND values reach the actual frame and block; native and Core agree.
example : Steps .spec (coreHost True True false (.values [.int .i32 7]) False False) (config .start)
    (config (.frame changed (.values [.int .i32 7]))) :=
  raw_trace (adequate True True false _ False False) _ _ (.inr ⟨changed, ⟨trivial, rfl, rfl⟩, ⟨trivial, rfl, rfl⟩⟩)
example : ∀ d, ¬ Step .spec (coreHost True True false (.values [.int .i32 7]) False False)
    (config (.frame changed (.values [.int .i32 7]))) d := by
  apply (CallerPolicy.frame_blocked_iff _ _).mpr
  simp [CallerStart.VoidResult]
example : V1.Execution.Steps (runtimeHost True True false (.values [.int .i32 7]) False False) (NoStart.initial prepared)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (.values [.int .i32 7]))) := native_raw_second _
example : FamilyInversion.Terminal (runtimeHost True True false (.values [.int .i32 7]) False False)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (.values [.int .i32 7]))) := by
  apply (CallerStart.frame_terminal_iff _ _ _ _ _).mpr
  simp [CallerStart.VoidResult]
example : behavioursOf .spec (coreHost True True false (.values [.int .i32 7]) False False) (config .start) = ∅ := by
  ext b
  rw [behaviour_iff (adequate True True false (.values [.int .i32 7]) False False)]
  simp [Returned, firstTrap, firstSuccess, secondReply, Divergent, CallerStart.VoidResult]

-- Countercontrol: FIRST raw values may carry into the next call instead of blocking early.
example : Steps .spec (HostTransport.coreHost (fun r => r = .values [.int .i32 7]) False) (config .start)
    (wrap store [.plain (.intConst .i32 7), .ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]) := raw_first_continues

-- Generic actual both-site reflection, not a selected runner or assumed target execution.
example (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost A B E q D₀ D₁) (config .start) d res) ↔
      ∃ n r, V1.Execution.Instantiation (runtimeHost A B E q D₀ D₁) HostTransport.nativeStore sourceModule
        [.func ⟨0⟩] n prepared.module r ∧ res = r.toCore :=
  native_result_iff (adequate A B E q D₀ D₁) (reply_sound A B E q D₀ D₁)
    (lime_compatible A B E q D₀ D₁) (core_compatible A B E q D₀ D₁) res
example (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Diverges .spec (coreHost A B E q D₀ D₁) (config .start) ↔
      V1.Execution.InstantiationDiverges (runtimeHost A B E q D₀ D₁) HostTransport.nativeStore sourceModule [.func ⟨0⟩] :=
  native_divergence_iff (adequate A B E q D₀ D₁) (reply_sound A B E q D₀ D₁)
    (lime_compatible A B E q D₀ D₁) (core_compatible A B E q D₀ D₁)

-- StoreWF + type-frontier do NOT preserve host identity (both slots can be Wasm).
def overwritten : V1.Execution.Store Unit := {prepared.store with funcs :=
  [.wasm ⟨[], []⟩ prepared.module function, .wasm ⟨[], []⟩ prepared.module function]}
example : Silmaril.Wasm.Lime1.Execution.StoreWF (overwritten.mapCode V1.Func.toLime) := by
  constructor
  · intro i t m c hf
    rcases i with _ | (_ | i) <;>
      simp_all [overwritten, prepared, HostTransport.nativeStore, CallerStart.prepared,
        Silmaril.Wasm.Execution.Runtime.Store.mapCode, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode,
        Silmaril.Wasm.Lime1.Execution.ModWF, CallerStart.instanceFor]
    all_goals rcases hf with ⟨rfl, rfl, rfl⟩; simp
  · simp [overwritten, prepared, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]
example : Silmaril.Wasm.Lime1.Execution.StoreExt (prepared.store.mapCode V1.Func.toLime)
    (overwritten.mapCode V1.Func.toLime) := by
  intro i fi hi
  rcases i with _ | (_ | i)
  · change some (.host ⟨[], []⟩ ()) = some fi at hi
    cases hi
    exact ⟨.wasm ⟨[], []⟩ prepared.module function.toLime, rfl, rfl⟩
  · change some (.wasm ⟨[], []⟩ prepared.module function.toLime) = some fi at hi
    cases hi
    exact ⟨.wasm ⟨[], []⟩ prepared.module function.toLime, rfl, rfl⟩
  · change ([] : List (Silmaril.Wasm.Execution.Runtime.FuncInst Silmaril.Wasm.Lime1.Func Unit))[i]? = some fi at hi
    simp at hi
example : overwritten.funcs[0]? ≠ some (.host ⟨[], []⟩ ()) := by simp [overwritten]

example (target : HostSemantics Unit) : ¬ Silmaril.Wasm.Lime1.Execution.HostCompatible
    (fun _ _ _ out => out = .returned {} .trap) target := by
  intro hc
  have hp := hc.1 () (prepared.store.mapCode V1.Func.toLime) [] {} .trap rfl allocated_wf
  obtain ⟨fi, hf, _⟩ := hp.2 0 (.host ⟨[], []⟩ ()) rfl
  cases hf
example {host : HostSemantics Unit} {F T : Store Unit → Prop}
    {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}
    (ha : Adequate host F T G D₀ D₁) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c)
    (hf : Entry.Finishes .spec host c d res) :
    ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ d = config (.done t r) ∧ res = r.toCore :=
  (instantiated_finishes_iff ha hc d res).mp hf

#print axioms valid
#print axioms imports
#print axioms prepare_exact
#print axioms bounds
#print axioms native_prefix
#print axioms native_second_reached
#print axioms native_two
#print axioms native_early_trap
#print axioms native_first_divergence
#print axioms native_second_divergence
#print axioms allocation
#print axioms instantiate_inv
#print axioms exists_entry
#print axioms first_host_iff
#print axioms second_call_inv
#print axioms second_host_iff
#print axioms early_trap_inv
#print axioms reachable
#print axioms no_divergence
#print axioms first_prefix
#print axioms second_prefix
#print axioms divergence_iff
#print axioms raw_trace
#print axioms finishes_iff
#print axioms instantiated_finishes_iff
#print axioms behaviour_iff
#print axioms instantiated_behaviours
#print axioms native_result_iff
#print axioms native_divergence_iff
#print axioms projected_finish
#print axioms first_blocked_iff
#print axioms second_blocked_iff
#print axioms instantiated_divergence_iff
#print axioms projected_finishes_iff
#print axioms adequate
#print axioms reply_sound
#print axioms lime_compatible
#print axioms core_compatible
#print axioms allocated_wf
#print axioms changed_wf
#print axioms changed_frontier
#print axioms native_success
#print axioms transported_success
#print axioms native_changed_seen
#print axioms core_changed_seen
#print axioms native_raw_second
#print axioms transported_second_divergence
#print axioms native_second_correspondence
#print axioms raw_first_continues
end Silmaril.Wasm.V1.SOS.SequentialStart
