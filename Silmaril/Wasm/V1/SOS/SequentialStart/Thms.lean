module
public import Silmaril.Wasm.V1.SOS.SequentialStart.Defs
import Silmaril.Proofs.Wasm.V1.SOS.SequentialStartWitness

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {F T : Store Unit → Prop}
  {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}

theorem valid : V1.Validation.ModuleValid sourceModule := Proofs.valid

theorem imports : V1.Execution.ImportsMatch HostTransport.nativeStore sourceModule [.func ⟨0⟩] := Proofs.imports

theorem prepare_exact : V1.Execution.prepare? HostTransport.nativeStore sourceModule [.func ⟨0⟩] = some prepared := Proofs.prepare_exact

theorem bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds HostTransport.limeStore sourceModule.toLime := Proofs.bounds

theorem native_prefix (host : V1.Execution.HostSemantics Unit) :
    V1.Execution.Steps host (NoStart.initial prepared) (nativeWrap prepared.store [.invoke ⟨0⟩, .source (.call ⟨0⟩)]) := Proofs.native_prefix host

theorem native_second_reached (host : V1.Execution.HostSemantics Unit) (s : V1.Execution.Store Unit)
    (hh : host () prepared.store [] (.returned s (.values []))) :
    V1.Execution.Steps host (NoStart.initial prepared) (nativeWrap s [.invoke ⟨0⟩]) := Proofs.native_second_reached host s hh

theorem native_two (host : V1.Execution.HostSemantics Unit) (s t : V1.Execution.Store Unit) (r : NativeResult)
    (h₁ : host () prepared.store [] (.returned s (.values [])))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ()))
    (h₂ : host () s [] (.returned t r)) (hv : CallerStart.VoidResult r) :
    V1.Execution.Instantiation host HostTransport.nativeStore sourceModule [.func ⟨0⟩] t prepared.module r := Proofs.native_two host s t r h₁ hf h₂ hv

theorem native_early_trap (host : V1.Execution.HostSemantics Unit) (t : V1.Execution.Store Unit)
    (hh : host () prepared.store [] (.returned t .trap)) :
    V1.Execution.Instantiation host HostTransport.nativeStore sourceModule [.func ⟨0⟩] t prepared.module .trap := Proofs.native_early_trap host t hh

theorem native_first_divergence (host : V1.Execution.HostSemantics Unit) (hh : host () prepared.store [] .diverged) :
    V1.Execution.InstantiationDiverges host HostTransport.nativeStore sourceModule [.func ⟨0⟩] := Proofs.native_first_divergence host hh

theorem native_second_divergence (host : V1.Execution.HostSemantics Unit) (s : V1.Execution.Store Unit)
    (h₁ : host () prepared.store [] (.returned s (.values [])))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] .diverged) :
    V1.Execution.InstantiationDiverges host HostTransport.nativeStore sourceModule [.func ⟨0⟩] := Proofs.native_second_divergence host s h₁ hf h₂

theorem allocation : allocModule? HostTransport.coreStore source [.func 0] [] [] [] = some (store, frame.module) := Proofs.allocation

theorem instantiate_inv {c : Config Unit}
    (h : Instantiate .spec host HostTransport.coreStore source [.func 0] c) : c = config .start := Proofs.instantiate_inv h

theorem exists_entry (host : HostSemantics Unit) : Instantiate .spec host HostTransport.coreStore source [.func 0] (config .start) := Proofs.exists_entry host

theorem first_host_iff (ha : Adequate host F T G D₀ D₁) (d : Config Unit) :
    Step .spec host (config .firstHost) d ↔
      (∃ s, F s ∧ d = config (.secondCall s)) ∨
      (∃ t, T t ∧ d = config (.earlyTrap t)) ∨ (D₀ ∧ d = config .firstHost) := Proofs.first_host_iff ha d

theorem second_call_inv (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) {d : Config Unit}
    (h : Step .spec host (config (.secondCall s)) d) : d = config (.secondHost s) := Proofs.second_call_inv ha s hs h

theorem second_host_iff (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) (d : Config Unit) :
    Step .spec host (config (.secondHost s)) d ↔
      (∃ t r, G s r t ∧ d = config (.label t r)) ∨ (D₁ s ∧ d = config (.secondHost s)) := Proofs.second_host_iff ha s hs d

theorem early_trap_inv {t : Store Unit} {d : Config Unit}
    (h : Step .spec host (config (.earlyTrap t)) d) : d = config (.label t .trap) := Proofs.early_trap_inv h

theorem reachable (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (h : Steps .spec host (config .start) c) : ∃ p, c = config p ∧ Admitted F T G p := Proofs.reachable ha h

theorem no_divergence (ha : Adequate host F T G D₀ D₁) (hn : ¬ Divergent F D₀ D₁) :
    ¬ Diverges .spec host (config .start) := Proofs.no_divergence ha hn

theorem first_prefix (host : HostSemantics Unit) : Steps .spec host (config .start) (config .firstHost) := Proofs.first_prefix host

theorem second_prefix (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) :
    Steps .spec host (config .start) (config (.secondHost s)) := Proofs.second_prefix ha s hs

theorem divergence_iff (ha : Adequate host F T G D₀ D₁) :
    Diverges .spec host (config .start) ↔ Divergent F D₀ D₁ := Proofs.divergence_iff ha

theorem raw_trace (ha : Adequate host F T G D₀ D₁) (t : Store Unit) (r : NativeResult)
    (hr : Returned F T G t r) : Steps .spec host (config .start) (config (.frame t r)) := Proofs.raw_trace ha t r hr

theorem finishes_iff (ha : Adequate host F T G D₀ D₁) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (config .start) d res ↔ ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧
      d = config (.done t r) ∧ res = r.toCore := Proofs.finishes_iff ha d res

theorem instantiated_finishes_iff (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host c d res ↔ ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧
      d = config (.done t r) ∧ res = r.toCore := Proofs.instantiated_finishes_iff ha hc d res

theorem behaviour_iff (ha : Adequate host F T G D₀ D₁) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (config .start) ↔
      (∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ Divergent F D₀ D₁) := Proofs.behaviour_iff ha b

theorem instantiated_behaviours (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    behavioursOf .spec host c = {b |
      (∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ Divergent F D₀ D₁)} := Proofs.instantiated_behaviours ha hc

theorem native_result_iff (ha : Adequate host F T G D₀ D₁) {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (res : Result) :
    (∃ d, Entry.Finishes .spec host (config .start) d res) ↔
      ∃ n r, V1.Execution.Instantiation src HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r ∧
        res = r.toCore := Proofs.native_result_iff ha hs hl hc res

theorem native_divergence_iff (ha : Adequate host F T G D₀ D₁) {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    Diverges .spec host (config .start) ↔
      V1.Execution.InstantiationDiverges src HostTransport.nativeStore sourceModule [.func ⟨0⟩] := Proofs.native_divergence_iff ha hs hl hc

theorem projected_finish (ha : Adequate host F T G D₀ D₁) {src : V1.Execution.HostSemantics Unit}
    (hs : ReplySound src F T G D₀ D₁) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c)
    (hf : Entry.Finishes .spec host c d res) :
    ∃ n r, V1.Execution.Instantiation src HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r ∧
      CallerPolicy.StoreRel n d.store ∧ d.frame = frame ∧ res = r.toCore := Proofs.projected_finish ha hs hc hf

theorem first_blocked_iff (ha : Adequate host F T G D₀ D₁) :
    (∀ d, ¬ Step .spec host (config .firstHost) d) ↔ (∀ s, ¬ F s) ∧ (∀ t, ¬ T t) ∧ ¬ D₀ := Proofs.first_blocked_iff ha

theorem second_blocked_iff (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) :
    (∀ d, ¬ Step .spec host (config (.secondHost s)) d) ↔ (∀ t r, ¬ G s r t) ∧ ¬ D₁ s := Proofs.second_blocked_iff ha s hs

theorem instantiated_divergence_iff (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    Diverges .spec host c ↔ Divergent F D₀ D₁ := Proofs.instantiated_divergence_iff ha hc

theorem projected_finishes_iff (ha : Adequate host F T G D₀ D₁) {X : Type} (project : Store Unit → X)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ project t = x ∧ res = r.toCore := Proofs.projected_finishes_iff ha project hc x res

theorem adequate (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Adequate (coreHost A B E q D₀ D₁) (firstSuccess A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := Proofs.adequate A B E q D₀ D₁

theorem reply_sound (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    ReplySound (runtimeHost A B E q D₀ D₁) (firstSuccess A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := Proofs.reply_sound A B E q D₀ D₁

theorem lime_compatible (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost A B E q D₀ D₁) (runtimeHost A B E q D₀ D₁) := Proofs.lime_compatible A B E q D₀ D₁

theorem core_compatible (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost A B E q D₀ D₁) (coreHost A B E q D₀ D₁) := Proofs.core_compatible A B E q D₀ D₁

theorem allocated_wf : Silmaril.Wasm.Lime1.Execution.StoreWF (prepared.store.mapCode V1.Func.toLime) := Proofs.allocated_wf

theorem changed_wf : Silmaril.Wasm.Lime1.Execution.StoreWF (nativeChanged.mapCode V1.Func.toLime) := Proofs.changed_wf

theorem changed_frontier : Silmaril.Wasm.Lime1.Execution.StoreExt (prepared.store.mapCode V1.Func.toLime)
    (nativeChanged.mapCode V1.Func.toLime) := Proofs.changed_frontier

theorem native_success : V1.Execution.Instantiation (runtimeHost True True false (.values []) False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] nativeChanged prepared.module (.values []) := Proofs.native_success

theorem transported_success : ∃ c d,
    Instantiate .spec (coreHost True True false (.values []) False False) HostTransport.coreStore source [.func 0] c ∧
    Entry.Finishes .spec (coreHost True True false (.values []) False False) c d (.values []) ∧
    Behaviour.returns [] ∈ behavioursOf .spec (coreHost True True false (.values []) False False) c ∧
    CallerPolicy.StoreRel nativeChanged d.store ∧ HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] := Proofs.transported_success

theorem native_changed_seen : V1.Execution.Steps (runtimeHost True True false (.values []) False False)
    (NoStart.initial prepared) (nativeWrap nativeChanged [.invoke ⟨0⟩]) := Proofs.native_changed_seen

theorem core_changed_seen : Steps .spec (coreHost True True false (.values []) False False)
    (config .start) (config (.secondHost changed)) := Proofs.core_changed_seen

theorem native_raw_second (q : NativeResult) :
    V1.Execution.Steps (runtimeHost True True false q False False) (NoStart.initial prepared)
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged q)) := Proofs.native_raw_second q

theorem transported_second_divergence : ∃ c,
    Instantiate .spec (coreHost True False false (.values []) False True) HostTransport.coreStore source [.func 0] c ∧
    Diverges .spec (coreHost True False false (.values []) False True) c := Proofs.transported_second_divergence

/-- Each successful first-site store has an actual native prefix reaching call2 at its projected store. -/
theorem native_second_correspondence {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (s : Store Unit) (hf : F s) : ∃ n,
    V1.Execution.Steps src (NoStart.initial prepared) (nativeWrap n [.invoke ⟨0⟩]) ∧
    n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧ CallerPolicy.StoreRel n s := Proofs.native_second_correspondence hs s hf

/-- Concrete countercontrol: a nonempty FIRST raw reply can reach call2, not block before it. -/
theorem raw_first_continues : Steps .spec
    (HostTransport.coreHost (fun r => r = .values [.int .i32 7]) False) (config .start)
    (wrap store [.plain (.intConst .i32 7), .ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]) :=
  Proofs.raw_first_continues

end Silmaril.Wasm.V1.SOS.SequentialStart
