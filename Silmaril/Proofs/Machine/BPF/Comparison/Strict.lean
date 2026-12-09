module

public import Silmaril.Machine.BPF.Comparison.Defs
import Silmaril.Proofs.Machine.BPF.Comparison.Prune
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Comparison
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Comparison
open Extended ISA ISA.Extended

private theorem deadArm_result {σ : Type} (cfg : Config) (d : Driver Imm KfuncId σ)
    (world : World σ) (ctx : Word) (n : Nat) :
    (run cfg deadArm d n (initial world ctx)).reason? =
      if n < 3 then none else some (.exit 0) := by
  match n with
  | 0 | 1 | 2 => rfl
  | k + 3 => rw [ite_eq_right (show ¬ k + 3 < 3 by omega)]; rfl

theorem deadArm_safe : Safety.FaultFree deadArm := by
  intro σ cfg env world ctx n reason t path
  obtain ⟨d, _, result⟩ := (run_iff _).mp path
  have h := deadArm_result cfg d world ctx n
  rw [result] at h
  split at h <;> simp [RunResult.reason?] at h

theorem deadArm_noCert (cert : List Safety.Facts) :
    Verifier.checkCert Safety.entry (Safety.transfer deadArm) cert = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨first, all⟩ := cert_iff.mp ok
  let jump := Safety.entry.write 0
  let bad := jump.advance 1
  have j : jump ∈ cert := (closedAt_iff.mp (all _ first)).2 (by decide +kernel)
  have b : bad ∈ cert := (closedAt_iff.mp (all _ j)).2 (by decide +kernel)
  exact (closedAt_iff.mp (all _ b)).1 rfl

end Silmaril.Proofs.Machine.BPF.Comparison
