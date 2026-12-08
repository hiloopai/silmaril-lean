module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Defs
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRaw
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawNative
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawContinuation
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawInstances
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawWitness

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {F : Values → Store Unit → Prop} {T : Store Unit → Prop}
  {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}

theorem void_append (p : Values) (r : NativeResult) :
    CallerStart.VoidResult (appendResult p r) ↔ r = .trap ∨ (p = [] ∧ r = .values []) := Proofs.void_append p r

theorem native_second_reached (host : V1.Execution.HostSemantics Unit) (p : Values) (s : V1.Execution.Store Unit)
    (hh : host () prepared.store [] (.returned s (.values p))) :
    V1.Execution.Steps host (NoStart.initial prepared) (nativeWrap s (V1.Execution.values p ++ [.invoke ⟨0⟩])) := Proofs.native_second_reached host p s hh

theorem native_raw_two (host : V1.Execution.HostSemantics Unit) (p : Values) (s t : V1.Execution.Store Unit) (r : NativeResult)
    (h₁ : host () prepared.store [] (.returned s (.values p)))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] (.returned t r)) :
    V1.Execution.Steps host (NoStart.initial prepared)
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult t (appendResult p r))) := Proofs.native_raw_two host p s t r h₁ hf h₂

theorem native_two (host : V1.Execution.HostSemantics Unit) (p : Values) (s t : V1.Execution.Store Unit) (r : NativeResult)
    (h₁ : host () prepared.store [] (.returned s (.values p)))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] (.returned t r))
    (hv : CallerStart.VoidResult (appendResult p r)) :
    V1.Execution.Instantiation host HostTransport.nativeStore sourceModule [.func ⟨0⟩] t prepared.module (appendResult p r) := Proofs.native_two host p s t r h₁ hf h₂ hv

theorem native_second_divergence (host : V1.Execution.HostSemantics Unit) (p : Values) (s : V1.Execution.Store Unit)
    (h₁ : host () prepared.store [] (.returned s (.values p)))
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (h₂ : host () s [] .diverged) :
    V1.Execution.InstantiationDiverges host HostTransport.nativeStore sourceModule [.func ⟨0⟩] := Proofs.native_second_divergence host p s h₁ hf h₂

theorem trap_inv (w : List Val) (t : Store Unit) {d : Config Unit}
    (h : Step .spec host (config (.trap w t)) d) :
    (∃ u, u.length < w.length ∧ d = config (.trap u t)) ∨
    (w = [] ∧ d = config (.frame t .trap)) := Proofs.trap_inv w t h

theorem first_host_iff (ha : Adequate host F T G D₀ D₁) (d : Config Unit) :
    Step .spec host (config .firstHost) d ↔
      (∃ p s, F p s ∧ d = config (.secondCall p s)) ∨
      (∃ t, T t ∧ d = config (.earlyTrap t)) ∨ (D₀ ∧ d = config .firstHost) := Proofs.first_host_iff ha d

theorem second_host_iff (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s) (d : Config Unit) :
    Step .spec host (config (.secondHost p s)) d ↔
      (∃ t q, G s (.values q) t ∧ d = config (.label t (.values (p ++ q)))) ∨
      (∃ t, G s .trap t ∧ d = config (.trap (coreValues p) t)) ∨
      (D₁ s ∧ d = config (.secondHost p s)) := Proofs.second_host_iff ha p s hp d

theorem second_call_inv (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s)
    {d : Config Unit} (h : Step .spec host (config (.secondCall p s)) d) : d = config (.secondHost p s) := Proofs.second_call_inv ha p s hp h

theorem reachable (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (h : Steps .spec host (config .start) c) : ∃ p, c = config p ∧ Admitted F T G p := Proofs.reachable ha h

theorem no_divergence (ha : Adequate host F T G D₀ D₁) (hn : ¬ Divergent F D₀ D₁) :
    ¬ Diverges .spec host (config .start) := Proofs.no_divergence ha hn

theorem first_prefix (host : HostSemantics Unit) : Steps .spec host (config .start) (config .firstHost) := Proofs.first_prefix host

theorem second_prefix (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s) :
    Steps .spec host (config .start) (config (.secondHost p s)) := Proofs.second_prefix ha p s hp

theorem divergence_iff (ha : Adequate host F T G D₀ D₁) :
    Diverges .spec host (config .start) ↔ Divergent F D₀ D₁ := Proofs.divergence_iff ha

theorem clear_trap (host : HostSemantics Unit) (p : Values) (t : Store Unit) :
    Steps .spec host (config (.trap (coreValues p) t)) (config (.label t .trap)) := Proofs.clear_trap host p t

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

theorem native_second_correspondence {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (p : Values) (s : Store Unit) (hp : F p s) : ∃ n,
    V1.Execution.Steps src (NoStart.initial prepared)
      (nativeWrap n (V1.Execution.values p ++ [.invoke ⟨0⟩])) ∧
    n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧ CallerPolicy.StoreRel n s := Proofs.native_second_correspondence hs p s hp

theorem trap_no_divergence (host : HostSemantics Unit) (w : List Val) (t : Store Unit) :
    ¬ Diverges .spec host (config (.trap w t)) := Proofs.trap_no_divergence host w t

theorem all_replies_supported_iff :
    (∀ t r, Returned F T G t r → CallerStart.VoidResult r) ↔
      (∀ p s t q, F p s → G s q t → q = .trap ∨ (p = [] ∧ q = .values [])) := Proofs.all_replies_supported_iff

theorem values_frame_step_iff (p q : Values) (t : Store Unit) (d : Config Unit) :
    Step .spec host (config (.frame t (.values (p ++ q)))) d ↔
      p = [] ∧ q = [] ∧ d = config (.done t (.values (p ++ q))) := Proofs.values_frame_step_iff p q t d

theorem empty_second_trace (ha : Adequate host F T G D₀ D₁) (p : Values) (s t : Store Unit)
    (hp : F p s) (hq : G s (.values []) t) :
    Steps .spec host (config .start) (config (.frame t (.values p))) := Proofs.empty_second_trace ha p s t hp hq

theorem second_blocked_iff (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s) :
    (∀ d, ¬ Step .spec host (config (.secondHost p s)) d) ↔ (∀ t r, ¬ G s r t) ∧ ¬ D₁ s := Proofs.second_blocked_iff ha p s hp

theorem instantiated_behaviours (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    behavioursOf .spec host c = {b |
      (∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ Divergent F D₀ D₁)} := Proofs.instantiated_behaviours ha hc

theorem instantiated_divergence_iff (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    Diverges .spec host c ↔ Divergent F D₀ D₁ := Proofs.instantiated_divergence_iff ha hc

theorem projected_finishes_iff (ha : Adequate host F T G D₀ D₁) {X : Type} (project : Store Unit → X)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ project t = x ∧ res = r.toCore := Proofs.projected_finishes_iff ha project hc x res

theorem first_blocked_iff (ha : Adequate host F T G D₀ D₁) :
    (∀ d, ¬ Step .spec host (config .firstHost) d) ↔ (∀ p s, ¬ F p s) ∧ (∀ t, ¬ T t) ∧ ¬ D₀ := Proofs.first_blocked_iff ha

theorem adequate (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Adequate (coreHost p A B E q D₀ D₁) (firstSuccess p A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := Proofs.adequate p A B E q D₀ D₁

theorem reply_sound (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    ReplySound (runtimeHost p A B E q D₀ D₁) (firstSuccess p A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := Proofs.reply_sound p A B E q D₀ D₁

theorem lime_compatible (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost p A B E q D₀ D₁) (runtimeHost p A B E q D₀ D₁) := Proofs.lime_compatible p A B E q D₀ D₁

theorem core_compatible (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost p A B E q D₀ D₁) (coreHost p A B E q D₀ D₁) := Proofs.core_compatible p A B E q D₀ D₁

theorem native_countertrace (p : Values) (q : NativeResult) :
    V1.Execution.Steps (runtimeHost p True True false q False False) (NoStart.initial prepared)
      (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (appendResult p q))) := Proofs.native_countertrace p q

theorem core_countertrace (p : Values) (q : NativeResult) :
    Steps .spec (coreHost p True True false q False False) (config .start)
      (config (.frame changed (appendResult p q))) := Proofs.core_countertrace p q

theorem native_trap (p : Values) : V1.Execution.Instantiation (runtimeHost p True True false .trap False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] nativeChanged prepared.module .trap := Proofs.native_trap p

theorem transported_trap (p : Values) : ∃ c d,
    Instantiate .spec (coreHost p True True false .trap False False) HostTransport.coreStore source [.func 0] c ∧
    Entry.Finishes .spec (coreHost p True True false .trap False False) c d .trap ∧
    Behaviour.traps ∈ behavioursOf .spec (coreHost p True True false .trap False False) c ∧
    CallerPolicy.StoreRel nativeChanged d.store ∧ HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] := Proofs.transported_trap p

theorem initial_related : Transport.CoreRelated (NoStart.initial prepared) (config .invoke) := Proofs.initial_related

theorem transported_countertrace (p : Values) (q : NativeResult) : ∃ c d,
    Instantiate .spec (coreHost p True True false q False False) HostTransport.coreStore source [.func 0] c ∧
    Steps .spec (coreHost p True True false q False False) c d ∧
    Transport.CoreRelated (CallerStart.config HostTransport.nativeStore ⟨0⟩
      (.frameResult nativeChanged (appendResult p q))) d := Proofs.transported_countertrace p q

theorem transported_second_divergence (p : Values) : ∃ c,
    Instantiate .spec (coreHost p True False false (.values []) False True) HostTransport.coreStore source [.func 0] c ∧
    Diverges .spec (coreHost p True False false (.values []) False True) c := Proofs.transported_second_divergence p

theorem values_second_observations (p q : Values) :
    behavioursOf .spec (coreHost p True True false (.values q) False False) (config .start) =
      {b | p = [] ∧ q = [] ∧ b = Behaviour.returns []} := Proofs.values_second_observations p q

theorem trap_second_observations (p : Values) :
    behavioursOf .spec (coreHost p True True false .trap False False) (config .start) = {Behaviour.traps} :=
  Proofs.trap_second_observations p

theorem values_second_no_native (p q : Values) (hne : p ++ q ≠ []) :
    ¬ ∃ n r, V1.Execution.Instantiation (runtimeHost p True True false (.values q) False False)
      HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r := Proofs.values_second_no_native p q hne

/-- Existing actual call inversion, reusable with an arbitrary caller continuation. -/
theorem call_continuation_inv (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) {d : Config Unit}
    (h : Step .spec host (wrap s (vals p ++ call :: tail)) d) :
    d = wrap s (vals p ++ (invoke ++ tail)) := Proofs.call_inv s p tail hf h

/-- Exact host outcome/context inversion; the values below the void call stay outside its arguments. -/
theorem host_continuation_inv (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) {d : Config Unit}
    (h : Step .spec host (wrap s (vals p ++ (invoke ++ tail))) d) :
    (∃ t r, host () s [] (.returned t r) ∧ d = wrap t (vals p ++ (r.toAdmin ++ tail))) ∨
    (host () s [] .diverged ∧ d = wrap s (vals p ++ (invoke ++ tail))) := Proofs.host_inv s p tail hf h

theorem host_continuation_return (s t : Store Unit) (p : List Val) (tail : List Admin) (r : Result)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) (hh : host () s [] (.returned t r)) :
    Step .spec host (wrap s (vals p ++ (invoke ++ tail))) (wrap t (vals p ++ (r.toAdmin ++ tail))) :=
  Proofs.host_return s t p tail r hf hh

theorem host_continuation_div (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) (hh : host () s [] .diverged) :
    Step .spec host (wrap s (vals p ++ (invoke ++ tail))) (wrap s (vals p ++ (invoke ++ tail))) :=
  Proofs.host_div s p tail hf hh

theorem generic_call_inv {H : Type} {host : HostSemantics H} (s : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (x : FuncIdx) (a : Nat) (hh : H)
    (hm : f.module.funcs[x.toNat]? = some a)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H))) {d : Config H}
    (h : Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ .plain (.call x) :: tail)]]⟩ d) :
    d = ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ ([.ref (.func a), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))]]⟩ :=
  Proofs.generic_call_inv s f p tail x a hh hm hf h

theorem generic_host_inv {H : Type} {host : HostSemantics H} (s : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (a : Nat) (hh : H)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H))) {d : Config H}
    (h : Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ ([.ref (.func a), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))]]⟩ d) :
    (∃ t r, host hh s [] (.returned t r) ∧ d = ⟨t, f, [.frame 0 f [.label 0 [] (vals p ++ (r.toAdmin ++ tail))]]⟩) ∨
    (host hh s [] .diverged ∧ d = ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ ([.ref (.func a), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))]]⟩) :=
  Proofs.generic_host_inv s f p tail a hh hf h

theorem generic_host_return {H : Type} {host : HostSemantics H} (s t : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (a : Nat) (hh : H) (r : Result)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H)))
    (ho : host hh s [] (.returned t r)) :
    Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ ([.ref (.func a), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))]]⟩
      ⟨t, f, [.frame 0 f [.label 0 [] (vals p ++ (r.toAdmin ++ tail))]]⟩ :=
  Proofs.generic_host_return s t f p tail a hh r hf ho

theorem generic_host_div {H : Type} {host : HostSemantics H} (s : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (a : Nat) (hh : H)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H)))
    (ho : host hh s [] .diverged) :
    Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ ([.ref (.func a), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))]]⟩
      ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ ([.ref (.func a), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))]]⟩ :=
  Proofs.generic_host_div s f p tail a hh hf ho

end Silmaril.Wasm.V1.SOS.SequentialRaw
