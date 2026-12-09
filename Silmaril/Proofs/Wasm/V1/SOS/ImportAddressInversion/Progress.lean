module
public import Silmaril.Wasm.V1.SOS.ImportAddressInversion.Defs
import Silmaril.Wasm.V1.SOS.CallNative.Thms
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddressInversion.Local
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddressInversion.Proofs
open ImportFamily ImportAddresses Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat} {a : Layout m n l} {host : NativeHost l} {R : Policy m l} {hn : Bound n} {schedule : List (Fin m)}

theorem history_native_iff (ha : Adequate host R a hn schedule) {remaining : List (Fin m)} {p : Values} {s : NativeStore l} :
    History R a hn schedule remaining p s ↔ ImportAddresses.History a host hn schedule remaining p s := by
  constructor
  · intro hh
    induction hh with
    | initial => exact .initial
    | values prior hr ih => exact .values ih ((ha _ _ _ _ prior _ _).mpr hr)
  · intro hh
    induction hh with
    | initial => exact .initial
    | values prior hr ih => exact .values ih ((ha _ _ _ _ ih _ _).mp hr)

theorem native_lookup (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule) :
    ImportAddresses.Lookup a host hn schedule := by
  intro i remaining p s hh
  exact hl _ _ _ _ ((history_native_iff ha).mpr hh)

theorem history_reached (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {remaining : List (Fin m)} {p : Values} {s : NativeStore l} (hh : History R a hn schedule remaining p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (body a hn remaining p s) :=
  ImportAddresses.history_reached (native_lookup ha hl) ((history_native_iff ha).mp hh)

theorem pending_reached (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore l} (hh : History R a hn schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (pending a hn i remaining p s) :=
  ImportAddresses.pending_reached (native_lookup ha hl) ((history_native_iff ha).mp hh)

theorem trap_reached (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s t : NativeStore l}
    (hh : History R a hn schedule (i :: remaining) p s) (hr : R i s .trap t) :
    Steps host (NoStart.initial (prepared a hn schedule)) (trapped a p (nativeCalls hn (physical a remaining)) t) :=
  (pending_reached ha hl hh).tail ((pending_step_iff host a hn i remaining p s (hl _ _ _ _ hh) _).mpr
    (.inr (.inl ⟨t, (ha _ _ _ _ hh _ _).mpr hr, rfl⟩)))

/-- Constructive trap completion, NOT necessity or a finite iff. No final function lookup. -/
theorem trap_instantiation (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s t : NativeStore l}
    (hh : History R a hn schedule (i :: remaining) p s) (hr : R i s .trap t) :
    Instantiation host (input a) (sourceModule a hn schedule) (supplied a) t (inst a) .trap := by
  refine ⟨ImportAddresses.valid a hn schedule, ImportAddresses.imports a hn schedule,
    prepared a hn schedule, ImportAddresses.prepare_exact a hn schedule, rfl, ?_⟩
  have hc := CallNative.generic_clear_trap (host := host) t (frame a) p (nativeCalls hn (physical a remaining))
  exact ((trap_reached ha hl hh hr).trans hc).tail
    (.frame (.pure _ _ (.labelTrap 0 [])) 0 (frame a)) |>.tail (.pure _ _ (.frameTrap 0 (frame a)))

theorem actual_adequate (host : NativeHost l) (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    Adequate host (replies a host) a hn schedule := by intro _ _ _ _ _ _ _; rfl
end Silmaril.Wasm.V1.SOS.ImportAddressInversion.Proofs
