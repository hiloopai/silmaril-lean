module
public import Silmaril.Wasm.V1.SOS.ImportBindings.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Admission
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Execution
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n : Nat}

theorem runtime_funcs (b : Bindings m n) (reply : Fin n → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m))
    {remaining : List (Fin m)} {p : Values} {s : NativeStore n}
    (hh : History b (runtimeHost reply) hn schedule remaining p s) : s.funcs = (prepared b hn schedule).store.funcs := by
  induction hh with
  | initial => rfl
  | @values i rest p q s t prior hr ih =>
    have ht : t = nativeBump (token b i) s := (Host.Outcome.returned.inj hr.2).1
    subst t
    exact ih

theorem runtime_lookup (b : Bindings m n) (reply : Fin n → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m)) :
    Lookup b (runtimeHost reply) hn schedule := by
  intro i remaining p s hh
  rw [runtime_funcs b reply hn schedule hh]
  exact prepared_lookup b hn schedule (b.slot i)

theorem empty_prefix_history (b : Bindings m n) (hn : Bound n) (part remaining : List (Fin m)) :
    History b (runtimeHost emptyReply) hn (part ++ remaining) remaining []
      (part.foldl (fun s i => nativeBump (token b i) s) (prepared b hn (part ++ remaining)).store) :=
  empty_segment (fun i s => nativeBump (token b i) s) (fun _ _ => ⟨rfl, rfl⟩) part remaining [] _

theorem empty_prefix_reached (b : Bindings m n) (hn : Bound n) (part remaining : List (Fin m)) :
    Steps (runtimeHost emptyReply) (NoStart.initial (prepared b hn (part ++ remaining)))
      (body b hn remaining [] (part.foldl (fun s i => nativeBump (token b i) s) (prepared b hn (part ++ remaining)).store)) :=
  history_reached (runtime_lookup b emptyReply hn _) (empty_prefix_history b hn part remaining)

theorem empty_instantiation (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    Instantiation (runtimeHost emptyReply) (input b) (sourceModule b hn schedule) (supplied n)
      (schedule.foldl (fun s i => nativeBump (token b i) s) (prepared b hn schedule).store) (moduleInstance n) (.values []) := by
  apply instantiate_values (runtime_lookup b emptyReply hn schedule)
  simpa using empty_prefix_history b hn schedule []
end Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
