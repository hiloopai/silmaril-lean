module
public import Silmaril.Wasm.V1.SOS.ImportAddresses.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Admission
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Execution
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat}

theorem runtime_funcs (a : Layout m n l) (reply : Fin l → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m))
    {remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hh : History a (runtimeHost reply) hn schedule remaining p s) : s.funcs = (prepared a hn schedule).store.funcs := by
  induction hh with
  | initial => rfl
  | @values i rest p q s t prior hr ih =>
    have ht : t = nativeBump (token a i) s := (Host.Outcome.returned.inj hr.2).1
    subst t
    exact ih

theorem runtime_lookup (a : Layout m n l) (reply : Fin l → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m)) :
    Lookup a (runtimeHost reply) hn schedule := by
  intro i remaining p s hh
  rw [runtime_funcs a reply hn schedule hh]
  exact prepared_lookup a hn schedule (a.location (a.slot i))

theorem empty_prefix_history (a : Layout m n l) (hn : Bound n) (part remaining : List (Fin m)) :
    History a (runtimeHost emptyReply) hn (part ++ remaining) remaining []
      (part.foldl (fun s i => nativeBump (token a i) s) (prepared a hn (part ++ remaining)).store) :=
  empty_segment (fun i s => nativeBump (token a i) s) (fun _ _ => ⟨rfl, rfl⟩) part remaining [] _

theorem empty_instantiation (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    Instantiation (runtimeHost emptyReply) (input a) (sourceModule a hn schedule) (supplied a)
      (schedule.foldl (fun s i => nativeBump (token a i) s) (prepared a hn schedule).store) (inst a) (.values []) := by
  apply instantiate_values (runtime_lookup a emptyReply hn schedule)
  simpa using empty_prefix_history a hn schedule []
end Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
