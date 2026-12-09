module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Native
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Observations
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
open ImportFamily ImportFamilyTransport ImportFamilyFinite ImportFamilyDivergence
open Silmaril.Wasm.Execution.Runtime
variable {k : Nat}

theorem absent_native_lookup (hk : Bound k) (schedule : List (Fin k)) : NativeLookup absentRuntime hk schedule :=
  native_lookup_of_after (by
    intro i next remaining p s q t hp hr
    exact hr.elim)

theorem absent_runtime_compatible : HostSemantics.Compatible V1.Func.toLime
    (absentRuntime (k := k)) absentRuntime := by
  intro i s args out ho
  exact ho.elim

theorem absent_core_compatible : Silmaril.Wasm.Lime1.Execution.HostCompatible
    (absentRuntime (k := k)) (absentHost k) := by
  constructor
  · intro i s args t r ho hwf; exact ho.elim
  · intro i s args out cs ho hr; exact ho.elim

theorem absent_native_pending (hk : Bound k) (i : Fin k) :
    V1.Execution.Steps absentRuntime (NoStart.initial (prepared hk [i])) (nativeParked hk i [] [] (prepared hk [i]).store) :=
  pending_prefix (absent_native_lookup hk [i]) .initial

/-- No-response global exclusion uses actual infinite transport and the Core rank theorem. -/
theorem absent_no_native_divergence (hk : Bound k) (schedule : List (Fin k)) :
    ¬ V1.Execution.InstantiationDiverges absentRuntime (input k) (sourceModule hk schedule) (supplied k) := by
  intro h
  exact absent_no_divergence hk schedule (exists_entry hk schedule _) (transported_divergence absent_runtime_compatible absent_core_compatible h)

theorem absent_native_observations (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ []) :
    V1.Execution.behavioursOf absentRuntime (NoStart.initial (prepared hk schedule)) = ∅ := by
  have hs : ReplyLift absentRuntime (absentReplies k) hk schedule := by
    intro i remaining p cs hp ns hn hrel r ct hr
    exact hr.elim
  have hd : DLift absentRuntime (absentReplies k) (fun _ _ => False) hk schedule := by
    intro i remaining p cs hp ns hn hrel hr
    exact hr.elim
  have ht : ¬ ∃ t, Outcome (absentReplies k) schedule (store hk schedule) t .trap := by
    rintro ⟨t, hh⟩
    exact hne ((absent_outcome_iff hk schedule t .trap).mp hh).1
  have hv : ¬ ∃ t, Outcome (absentReplies k) schedule (store hk schedule) t (.values []) := by
    rintro ⟨t, hh⟩
    exact hne ((absent_outcome_iff hk schedule t (.values [])).mp hh).1
  have hr : ¬ ReachedD (absentReplies k) (fun _ _ => False) hk schedule := by
    rintro ⟨_, _, _, _, _, hh⟩
    exact hh
  ext b
  rw [native_behaviour_cases (absent_adequate hk schedule) (absent_lookup hk schedule) (absent_D_adequate hk schedule)
    hs hd (absent_native_lookup hk schedule) absent_runtime_compatible absent_core_compatible b]
  simp [ht, hv, hr]
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
