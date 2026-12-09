module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Exact
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Local
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem absent_lookup {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    NativeLookup noHostCalls hk schedule := by
  intro i remaining p s hh
  cases hh with
  | initial => exact prepared_lookup hk _ i
  | values prior hr => exact hr.elim

/-- Exact native finite absence classifier, including the genuinely empty start. -/
theorem absent_instantiation_iff {k : Nat} (hk : Bound k) (schedule : List (Fin k))
    {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation noHostCalls (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      schedule = [] ∧ t = (prepared hk schedule).store ∧ m = moduleInstance k ∧ r = .values [] := by
  constructor
  · intro h
    obtain ⟨hm, ho, _⟩ := (actual_instantiation_iff (absent_lookup hk schedule)).mp h
    cases ho with
    | values hh =>
      cases hh with
      | initial => exact ⟨rfl, rfl, hm, rfl⟩
      | values prior hr => exact hr.elim
    | trap hh hr => exact hr.elim
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact (actual_instantiation_iff (absent_lookup hk [])).mpr ⟨rfl, .values .initial, rfl⟩

theorem absent_pending {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k)) :
    Steps noHostCalls (NoStart.initial (prepared hk (i :: remaining)))
      (parked hk i remaining [] (prepared hk (i :: remaining)).store) :=
  pending_prefix (actual_adequate _ _ _) (absent_lookup hk (i :: remaining)) .initial

theorem absent_parked_no_step {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k))
    {d : V1.Execution.Config (Fin k)} :
    ¬ Step noHostCalls (parked hk i remaining [] (prepared hk (i :: remaining)).store) d := by
  intro hs
  rcases (parked_step_iff _ _ _ _ _ _ (prepared_lookup hk (i :: remaining) i) _).mp hs with
    ⟨_, _, hr, _⟩ | ⟨_, hr, _⟩ | ⟨hr, _⟩ <;> exact hr.elim

theorem final_deletion_classified {k : Nat} (hk : Bound k) (i : Fin k) :
    ResultPolicy (nativeReplies deletingHost) hk [i] {(prepared hk [i]).store with funcs := []} (.values []) := by
  have hl : Lookup (nativeReplies deletingHost) hk [i] := lookup_of_after (by
    intro current next remaining p s q t hp hr
    have hn := segment_remaining_le hp
    change (current :: next :: remaining).length ≤ [i].length at hn
    simp only [List.length_cons, List.length_nil] at hn
    omega)
  exact ((instantiation_iff (actual_adequate _ _ _) hl).mp (final_deletion hk i)).2.1
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
