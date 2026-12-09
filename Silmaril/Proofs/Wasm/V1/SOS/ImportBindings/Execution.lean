module
public import Silmaril.Wasm.V1.SOS.ImportBindings.Defs
import Silmaril.Wasm.V1.SOS.CallNative.Thms
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Admission
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n : Nat} {b : Bindings m n} {host : NativeHost n} {hn : Bound n}

/-- Slot-to-address lookup uses the FULL module table, independently of the host-token permutation. -/
theorem module_lookup (b : Bindings m n) (hn : Bound n) (i : Fin m) :
    (nativeFrame n).module.funcs[(index hn (b.slot i)).toNat]? = some (address (b.slot i)) :=
  ImportFamily.module_lookup hn (b.slot i)

theorem call_step (b : Bindings m n) (host : NativeHost n) (hn : Bound n) (i : Fin m)
    (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    Step host (body b hn (i :: remaining) p s) (pending b hn i remaining p s) :=
  ImportFamilyNativeFinite.body_call_step host hn (b.slot i) (physical b remaining) p s

theorem pending_return (b : Bindings m n) (hn : Bound n) (i : Fin m) (remaining : List (Fin m))
    (p q : Values) (s t : NativeStore n)
    (hf : s.funcs[(b.slot i).val]? = some (.host ⟨[], []⟩ (token b i)))
    (hr : host (token b i) s [] (.returned t (.values q))) :
    Step host (pending b hn i remaining p s) (body b hn remaining (p ++ q) t) := by
  simpa [pending, body, ImportFamilyNativeFinite.parked, nativeBody, nativeWrap, result, values, List.map_append, List.append_assoc] using
    (CallNative.generic_host_return s t (nativeFrame n) p (nativeCalls hn (physical b remaining)) (address (b.slot i)) (token b i) (.values q) hf hr)

theorem initial_body (b : Bindings m n) (host : NativeHost n) (hn : Bound n) (schedule : List (Fin m)) :
    Step host (NoStart.initial (prepared b hn schedule)) (body b hn schedule [] (prepared b hn schedule).store) := by
  simpa [NoStart.initial, prepared, function, body, nativeBody, nativeCalls, nativeWrap, nativeFrame,
    values, expression, List.map_map, Function.comp_def] using
    (Step.invokeWasm (host := host) (prepared b hn schedule).store (nativeFrame n) ⟨n⟩ ⟨[], []⟩
      (moduleInstance n) (function hn (physical b schedule)) [] (start_lookup b hn schedule) rfl (by decide))

theorem history_reached {schedule remaining : List (Fin m)} {p : Values} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule remaining p s) :
    Steps host (NoStart.initial (prepared b hn schedule)) (body b hn remaining p s) := by
  induction hh with
  | initial => exact Relation.ReflTransGen.single (initial_body b host hn _)
  | @values i rest p q s t prior hr ih =>
    exact (ih.tail (call_step b host hn i rest p s)).tail (pending_return b hn i rest p q s t (hl _ _ _ _ prior) hr)

theorem pending_reached {schedule : List (Fin m)} {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared b hn schedule)) (pending b hn i remaining p s) :=
  (history_reached hl hh).tail (call_step b host hn i remaining p s)

theorem history_frame {schedule : List (Fin m)} {p : Values} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule [] p s) :
    Steps host (NoStart.initial (prepared b hn schedule)) (nativeResultFrame s (.values p)) := by
  apply (history_reached hl hh).tail
  simpa only [body, physical, List.map_nil, nativeBody, nativeCalls, List.map_nil, List.append_nil, nativeWrap, nativeResultFrame, result] using
    (Step.frame (Step.pure (host := host) s (nativeFrame n) (.labelDone 0 [] p)) 0 (nativeFrame n))

theorem instantiate_values {schedule : List (Fin m)} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule [] [] s) :
    Instantiation host (input b) (sourceModule b hn schedule) (supplied n) s (moduleInstance n) (.values []) :=
  ⟨valid b hn schedule, imports b hn schedule, prepared b hn schedule, prepare_exact b hn schedule, rfl,
    (history_frame hl hh).tail (.pure _ _ (.frameDone 0 (nativeFrame n) [] rfl))⟩
end Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
