module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Calls
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Cleanup
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Results
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Classification
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Exact
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Absence
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Witness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open V1.Execution


theorem generic_pending_step_iff {H : Type} (host : HostSemantics H) (s : Store H) (f : Frame)
    (p : Values) (tail : List Admin) (a : FuncAddr) (fn : H)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (d : V1.Execution.Config H) :
    Step host ⟨s, f, [.frame 0 f [.label 0 [] (values p ++ .invoke a :: tail)]]⟩ d ↔
      (∃ t q, host fn s [] (.returned t (.values q)) ∧
        d = ⟨t, f, [.frame 0 f [.label 0 [] (values (p ++ q) ++ tail)]]⟩) ∨
      (∃ t, host fn s [] (.returned t .trap) ∧
        d = ⟨t, f, [.frame 0 f [.label 0 [] (values p ++ .trap :: tail)]]⟩) ∨
      (host fn s [] .diverged ∧ d = ⟨s, f, [.frame 0 f [.label 0 [] (values p ++ .invoke a :: tail)]]⟩) :=
  Proofs.generic_pending_step_iff host s f p tail a fn hf d

theorem pending_callout {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k))
    (p : Values) (s : NativeStore k) (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) :
    CalloutAt (parked hk i remaining p s) (callout hk i remaining p) :=
  Proofs.pending_callout hk i remaining p s hf

theorem parked_step_iff {k : Nat} (host : NativeHost k) (hk : Bound k) (i : Fin k)
    (remaining : List (Fin k)) (p : Values) (s : NativeStore k)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (d : V1.Execution.Config (Fin k)) :
    Step host (parked hk i remaining p s) d ↔
      (∃ t q, host i s [] (.returned t (.values q)) ∧ d = nativeBody hk remaining (p ++ q) t) ∨
      (∃ t, host i s [] (.returned t .trap) ∧ d = trapped p (nativeCalls hk remaining) t) ∨
      (host i s [] .diverged ∧ d = parked hk i remaining p s) :=
  Proofs.parked_step_iff host hk i remaining p s hf d

theorem parked_next {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k}
    {schedule : List (Fin k)} (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History R hk schedule (i :: remaining) p s) {d : V1.Execution.Config (Fin k)}
    (hs : Step host (parked hk i remaining p s) d) :
    ∃ c : Control k, d = config hk schedule c ∧ Admitted R hk schedule c :=
  Proofs.parked_next ha hl hh hs

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem pure_ne_call {before after : List Admin} (hp : PureStep before after) (i : FuncIdx) :
    firstRedex before ≠ some (.source (.call i)) :=
  Proofs.pure_ne_call hp i

theorem call_inv {H : Type} {host : HostSemantics H} {c d : V1.Execution.Config H}
    (h : Step host c d) {i : FuncIdx} {a : FuncAddr} {p : List Value} {tail : List Admin}
    (hc : c.code = values p ++ .source (.call i) :: tail)
    (hf : c.frame.module.funcs[i.toNat]? = some a) :
    d = ⟨c.store, c.frame, values p ++ .invoke a :: tail⟩ :=
  Proofs.call_inv h hc hf

theorem map_values (vs : List Value) : List.map value vs = values vs :=
  Proofs.map_values vs

theorem pure_label_call {n : Nat} {cont : Expr} {after : List Admin} {i : FuncIdx}
    {p : List Value} {tail : List Admin}
    (h : PureStep [.label n cont (values p ++ .source (.call i) :: tail)] after) : False :=
  Proofs.pure_label_call h

theorem body_call_step {k : Nat} (host : NativeHost k) (hk : Bound k) (i : Fin k)
    (remaining : List (Fin k)) (p : Values) (s : NativeStore k) :
    Step host (nativeBody hk (i :: remaining) p s) (parked hk i remaining p s) :=
  Proofs.body_call_step host hk i remaining p s

theorem body_call_successor {k : Nat} {host : NativeHost k} {hk : Bound k} {i : Fin k}
    {remaining : List (Fin k)} {p : Values} {s : NativeStore k} {d : V1.Execution.Config (Fin k)}
    (hs : Step host (nativeBody hk (i :: remaining) p s) d) : d = parked hk i remaining p s :=
  Proofs.body_call_successor hs

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem pure_trap_after {before after : List Admin} (hp : PureStep before after)
    (hc : firstRedex before = some .trap) : after = [.trap] :=
  Proofs.pure_trap_after hp hc

theorem trap_inv {H : Type} {host : HostSemantics H} {c d : V1.Execution.Config H}
    (h : Step host c d) {p : List Value} {tail : List Admin}
    (hc : c.code = values p ++ .trap :: tail) :
    d.store = c.store ∧ d.frame = c.frame ∧ ∃ q rest, d.code = values q ++ .trap :: rest :=
  Proofs.trap_inv h hc

theorem pure_label_trapped {n : Nat} {cont : Expr} {after : List Admin}
    {p : List Value} {tail : List Admin}
    (h : PureStep [.label n cont (values p ++ .trap :: tail)] after) : after = [.trap] :=
  Proofs.pure_label_trapped h

theorem trapped_successor {k : Nat} {host : NativeHost k} {p : Values} {tail : List Admin}
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} (h : Step host (trapped p tail s) d) :
    (∃ q rest, d = trapped q rest s) ∨ d = nativeResultFrame s .trap :=
  Proofs.trapped_successor h

theorem trap_prefix_step {k : Nat} (host : NativeHost k) (s : NativeStore k) (p : Values) (v : Value) (tail : List Admin) :
    Step host (trapped (p ++ [v]) tail s) (trapped p tail s) :=
  Proofs.trap_prefix_step host s p v tail

theorem trap_tail_step {k : Nat} (host : NativeHost k) (s : NativeStore k) (p : Values) (x : Admin) (tail : List Admin) :
    Step host (trapped p (x :: tail) s) (trapped p tail s) :=
  Proofs.trap_tail_step host s p x tail

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem result_no_step {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {r : NativeResult} {d : V1.Execution.Config H} : ¬ Step host ⟨s, f, result r⟩ d :=
  Proofs.result_no_step

theorem entry_successor {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    {d : V1.Execution.Config (Fin k)} (h : Step host (NoStart.initial (prepared hk schedule)) d) :
    d = nativeBody hk schedule [] (prepared hk schedule).store :=
  Proofs.entry_successor h

theorem body_nil_successor {k : Nat} {host : NativeHost k} {hk : Bound k} {p : Values}
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} (h : Step host (nativeBody hk [] p s) d) :
    d = nativeResultFrame s (.values p) :=
  Proofs.body_nil_successor h

theorem frame_successor {k : Nat} {host : NativeHost k} {s : NativeStore k} {r : NativeResult}
    {d : V1.Execution.Config (Fin k)} (h : Step host (nativeResultFrame s r) d) :
    CallerStart.VoidResult r ∧ d = nativeDone s r :=
  Proofs.frame_successor h

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem next {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {c : Control k}
    (hadm : Admitted R hk schedule c) {d : V1.Execution.Config (Fin k)}
    (hs : Step host (config hk schedule c) d) :
    ∃ c' : Control k, d = config hk schedule c' ∧ Admitted R hk schedule c' :=
  Proofs.next ha hl hadm hs

theorem reachable {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : V1.Execution.Config (Fin k)}
    (hs : Steps host (NoStart.initial (prepared hk schedule)) d) :
    ∃ c : Control k, d = config hk schedule c ∧ Admitted R hk schedule c :=
  Proofs.reachable ha hl hs

theorem result_injective {r q : NativeResult} (he : result r = result q) : r = q :=
  Proofs.result_injective he

theorem result_control {k : Nat} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    {c : Control k} {r : NativeResult} (ha : Admitted R hk schedule c)
    (hc : (config hk schedule c).code = result r) :
    ∃ s, c = .done s r ∧ ResultPolicy R hk schedule s r ∧ CallerStart.VoidResult r :=
  Proofs.result_control ha hc

theorem finishes_only {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : V1.Execution.Config (Fin k)}
    {r : NativeResult} (hs : Steps host (NoStart.initial (prepared hk schedule)) d)
    (hc : d.code = result r) :
    ∃ t, ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r ∧ d = nativeDone t r :=
  Proofs.finishes_only ha hl hs hc

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem history_native_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) {remaining : List (Fin k)} {p : Values} {s : NativeStore k} :
    NativeHistory host hk schedule remaining p s ↔ History R hk schedule remaining p s :=
  Proofs.history_native_iff ha

theorem native_lookup {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) : NativeLookup host hk schedule :=
  Proofs.native_lookup ha hl

theorem policy_history_reached {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule remaining : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {p : Values} {s : NativeStore k}
    (hh : History R hk schedule remaining p s) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeBody hk remaining p s) :=
  Proofs.policy_history_reached ha hl hh

theorem pending_prefix {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History R hk schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared hk schedule)) (parked hk i remaining p s) :=
  Proofs.pending_prefix ha hl hh

theorem outcome_native_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) {t : NativeStore k} {r : NativeResult} :
    Outcome (nativeReplies host) schedule (prepared hk schedule).store t r ↔ ResultPolicy R hk schedule t r :=
  Proofs.outcome_native_iff ha

theorem outcome_steps {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {t : NativeStore k} {r : NativeResult}
    (ho : ResultPolicy R hk schedule t r) (hv : CallerStart.VoidResult r) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeDone t r) :=
  Proofs.outcome_steps ha hl ho hv

theorem finishes_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : V1.Execution.Config (Fin k)} {r : NativeResult} :
    (Steps host (NoStart.initial (prepared hk schedule)) d ∧ d.code = result r) ↔
      ∃ t, ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r ∧ d = nativeDone t r :=
  Proofs.finishes_iff ha hl

theorem result_store_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {t : NativeStore k} {r : NativeResult} :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeDone t r) ↔
      ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r :=
  Proofs.result_store_iff ha hl

theorem instantiation_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r :=
  Proofs.instantiation_iff ha hl

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem lookup_of_after {k : Nat} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : LookupAfter R hk schedule) : Lookup R hk schedule :=
  Proofs.lookup_of_after hl

theorem instantiation_iff_of_after {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : LookupAfter R hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r :=
  Proofs.instantiation_iff_of_after ha hl

theorem actual_adequate {k : Nat} (host : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) :
    Adequate host (nativeReplies host) hk schedule :=
  Proofs.actual_adequate host hk schedule

theorem actual_instantiation_iff {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : NativeLookup host hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ Outcome (nativeReplies host) schedule (prepared hk schedule).store t r ∧ CallerStart.VoidResult r :=
  Proofs.actual_instantiation_iff hl

theorem runtime_instantiation_iff {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k))
    {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation (runtimeHost reply) (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ Outcome (nativeReplies (runtimeHost reply)) schedule (prepared hk schedule).store t r ∧ CallerStart.VoidResult r :=
  Proofs.runtime_instantiation_iff reply hk schedule

theorem withD_adequate {k : Nat} (host : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (withD host) (nativeReplies host) hk schedule :=
  Proofs.withD_adequate host hk schedule

theorem withD_instantiation_iff {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : NativeLookup host hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation (withD host) (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r :=
  Proofs.withD_instantiation_iff hl

theorem word_history_length {k : Nat} {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : NativeHistory (runtimeHost wordReply) hk schedule remaining p s) :
    p.length + remaining.length = schedule.length :=
  Proofs.word_history_length hh

theorem word_no_instantiation {k : Nat} {hk : Bound k} {schedule : List (Fin k)} (hne : schedule ≠ [])
    {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (runtimeHost wordReply) (input k) (sourceModule hk schedule) (supplied k) t m r :=
  Proofs.word_no_instantiation hne

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem absent_lookup {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    NativeLookup noHostCalls hk schedule :=
  Proofs.absent_lookup hk schedule

theorem absent_instantiation_iff {k : Nat} (hk : Bound k) (schedule : List (Fin k))
    {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation noHostCalls (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      schedule = [] ∧ t = (prepared hk schedule).store ∧ m = moduleInstance k ∧ r = .values [] :=
  Proofs.absent_instantiation_iff hk schedule

theorem absent_pending {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k)) :
    Steps noHostCalls (NoStart.initial (prepared hk (i :: remaining)))
      (parked hk i remaining [] (prepared hk (i :: remaining)).store) :=
  Proofs.absent_pending hk i remaining

theorem absent_parked_no_step {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k))
    {d : V1.Execution.Config (Fin k)} :
    ¬ Step noHostCalls (parked hk i remaining [] (prepared hk (i :: remaining)).store) d :=
  Proofs.absent_parked_no_step hk i remaining

theorem final_deletion_classified {k : Nat} (hk : Bound k) (i : Fin k) :
    ResultPolicy (nativeReplies deletingHost) hk [i] {(prepared hk [i]).store with funcs := []} (.values []) :=
  Proofs.final_deletion_classified hk i

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem word_raw_frame : Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
    (nativeResultFrame fourth (.values rawFinal)) :=
  Proofs.word_raw_frame

theorem raw_frame_blocked {k : Nat} {host : NativeHost k} {p : Values} (hne : p ≠ [])
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} : ¬ Step host (nativeResultFrame s (.values p)) d :=
  Proofs.raw_frame_blocked hne

theorem mixed_word_no_instantiation {t : NativeStore 3} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (runtimeHost wordReply) (input 3) (sourceModule threeBound mixed) (supplied 3) t m r :=
  Proofs.mixed_word_no_instantiation

theorem trap_middle_history : NativeHistory (runtimeHost thirdTrapReply) threeBound mixed
    [⟨1, by decide⟩, ⟨0, by decide⟩] rawPrefix second :=
  Proofs.trap_middle_history

theorem trap_middle_pending : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) :=
  Proofs.trap_middle_pending

theorem trap_raw_step : Step (runtimeHost thirdTrapReply)
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second)
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  Proofs.trap_raw_step

theorem trap_raw_reached : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  Proofs.trap_raw_reached

theorem trap_partial_prefix : Step (runtimeHost thirdTrapReply)
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third)
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  Proofs.trap_partial_prefix

theorem trap_partial_tail : Step (runtimeHost thirdTrapReply)
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) (trapped rawPrefix [] third) :=
  Proofs.trap_partial_tail

theorem trap_partial_prefix_reached : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  Proofs.trap_partial_prefix_reached

theorem trap_partial_tail_reached : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix [] third) :=
  Proofs.trap_partial_tail_reached

theorem trap_native_finish : Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed)
    (supplied 3) third (moduleInstance 3) .trap :=
  Proofs.trap_native_finish

theorem trap_exact_policy : ResultPolicy (nativeReplies (runtimeHost thirdTrapReply)) threeBound mixed third .trap :=
  Proofs.trap_exact_policy

theorem success_native_finish : Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed)
    (supplied 3) fourth (moduleInstance 3) (.values []) :=
  Proofs.success_native_finish

theorem word_middle_history : NativeHistory (runtimeHost wordReply) threeBound mixed
    [⟨1, by decide⟩, ⟨0, by decide⟩] rawPrefix second :=
  Proofs.word_middle_history

theorem withD_raw_pending : Steps (withD (runtimeHost wordReply)) (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) :=
  Proofs.withD_raw_pending

theorem withD_raw_self_step : Step (withD (runtimeHost wordReply))
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second)
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) :=
  Proofs.withD_raw_self_step

theorem withD_raw_delay_classified : ∃ c : Control 3,
    parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second = config threeBound mixed c ∧
      Admitted (nativeReplies (runtimeHost wordReply)) threeBound mixed c :=
  Proofs.withD_raw_delay_classified

theorem withD_no_supported_finish {t : NativeStore 3} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (withD (runtimeHost wordReply)) (input 3) (sourceModule threeBound mixed) (supplied 3) t m r :=
  Proofs.withD_no_supported_finish

theorem stores_exact : third.globals = [global (⟨0, by decide⟩ : Fin 3), global (⟨2, by decide⟩ : Fin 3), global (⟨1, by decide⟩ : Fin 3)] ∧
    fourth.globals = [global (⟨0, by decide⟩ : Fin 3), global (⟨2, by decide⟩ : Fin 3), global (⟨1, by decide⟩ : Fin 3), global (⟨0, by decide⟩ : Fin 3)] :=
  Proofs.stores_exact

end
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite
