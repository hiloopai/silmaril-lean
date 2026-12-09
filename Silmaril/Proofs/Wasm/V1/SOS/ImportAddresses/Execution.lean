module
public import Silmaril.Wasm.V1.SOS.ImportAddresses.Defs
import Silmaril.Wasm.V1.SOS.CallNative.Thms
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Admission
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat} {a : Layout m n l} {host : NativeHost l} {hn : Bound n}

theorem call_step (a : Layout m n l) (host : NativeHost l) (hn : Bound n) (i : Fin m)
    (remaining : List (Fin m)) (p : Values) (s : NativeStore l) :
    Step host (body a hn (i :: remaining) p s) (pending a hn i remaining p s) :=
  CallNative.generic_call_step s (frame a) p (nativeCalls hn (physical a remaining)) (index hn (a.slot i)) (target a i) (module_lookup a hn (a.slot i))

theorem pending_return (a : Layout m n l) (hn : Bound n) (i : Fin m) (remaining : List (Fin m))
    (p q : Values) (s t : NativeStore l)
    (hf : s.funcs[(target a i).value]? = some (.host ⟨[], []⟩ (token a i)))
    (hr : host (token a i) s [] (.returned t (.values q))) :
    Step host (pending a hn i remaining p s) (body a hn remaining (p ++ q) t) := by
  simpa [pending, body, wrap, result, values, List.map_append, List.append_assoc] using
    (CallNative.generic_host_return s t (frame a) p (nativeCalls hn (physical a remaining)) (target a i) (token a i) (.values q) hf hr)

theorem initial_body (a : Layout m n l) (host : NativeHost l) (hn : Bound n) (schedule : List (Fin m)) :
    Step host (NoStart.initial (prepared a hn schedule)) (body a hn schedule [] (prepared a hn schedule).store) := by
  simpa [NoStart.initial, prepared, function, body, nativeCalls, wrap, frame,
    values, expression, List.map_map, Function.comp_def] using
    (Step.invokeWasm (host := host) (prepared a hn schedule).store (frame a) ⟨l⟩ ⟨[], []⟩
      (inst a) (function hn (physical a schedule)) [] (start_address_lookup a hn schedule) rfl (by decide))

theorem history_reached {schedule remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule remaining p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (body a hn remaining p s) := by
  induction hh with
  | initial => exact Relation.ReflTransGen.single (initial_body a host hn _)
  | @values i rest p q s t prior hr ih =>
    exact (ih.tail (call_step a host hn i rest p s)).tail (pending_return a hn i rest p q s t (hl _ _ _ _ prior) hr)

theorem pending_reached {schedule : List (Fin m)} {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (pending a hn i remaining p s) :=
  (history_reached hl hh).tail (call_step a host hn i remaining p s)

theorem history_frame {schedule : List (Fin m)} {p : Values} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule [] p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (resultFrame a s p) := by
  apply (history_reached hl hh).tail
  simpa only [body, physical, List.map_nil, List.append_nil, nativeCalls, wrap, resultFrame] using
    (Step.frame (Step.pure (host := host) s (frame a) (.labelDone 0 [] p)) 0 (frame a))

theorem instantiate_values {schedule : List (Fin m)} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule [] [] s) :
    Instantiation host (input a) (sourceModule a hn schedule) (supplied a) s (inst a) (.values []) :=
  ⟨valid a hn schedule, imports a hn schedule, prepared a hn schedule, prepare_exact a hn schedule, rfl,
    (history_frame hl hh).tail (.pure _ _ (.frameDone 0 (frame a) [] rfl))⟩
end Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
