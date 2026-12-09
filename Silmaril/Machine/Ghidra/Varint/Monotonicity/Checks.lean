module

import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity

-- Guard the actual get domain, including a failed second read.
private def truncated : Codec.State := { base := 16, bytes := #[some 128] }

private theorem admitted_truncated : Admitted (.call .get) truncated {} := by
  intro a b _ hb
  change none = some b at hb
  contradiction

private theorem truncated_fault (y : Outcome) :
    translated (.call .get) truncated {} y ↔ y = .error (.bounds .load 17 1) := by
  rw [translated_iff admitted_truncated]
  simp only [spec, runs, requests, exists_eq_left]
  rfl

private theorem long_get : ¬ Admitted (.call .get)
    { base := 16, bytes := #[some 128, some 128] } {} :=
  fun h => (by decide : ¬ ((128 : UInt8).toNat < 128 ∨ (128 : UInt8).toNat < 128))
    (h 128 128 rfl rfl)

private theorem long_put : ¬ Admitted (.call (.put 16384)) {} {} :=
  show ¬ (16384 : UInt64).toNat < 16384 by decide

-- A successful length is hidden by the first store fault. No get is run.
private theorem first_fault (w : UInt64) (y : Outcome) :
    translated (mix w 128) { bytes := #[] } {} y ↔ y = .error (.bounds .store 17 1) := by
  have adm := (line_admitted _).mp (mix_admitted w 128 (by decide) { bytes := #[] } {})
  rw [mix, line_iff _ adm, Short.execs_iff _ _ _ adm]
  rfl

private theorem empty_lift :
    Codec.invokeChecked [] .get {} 0 truncated 0 = .error .badPC :=
  rejected (by rfl) _ _ _

private theorem terminal_needed :
    execute code 0 0 { rdi := 0 } ≠ execute code budget 0 { rdi := 0 } := by
  obtain ⟨r, h, _⟩ := finished { rdi := 0 } (by decide) budget (Nat.le_refl _)
  rw [h, execute]
  simp

private theorem empty_oracle : ¬ Exact (fun _ _ _ _ => False) :=
  fun h => (h (.length 0) {} {} trivial _).mpr rfl

#print axioms refinement_iff
#print axioms compile_seq_mono
#print axioms observed_iff
#print axioms translated_frame
#print axioms terminates
#print axioms strict_mix
#print axioms oracle_criterion
#print axioms scan_prefix
#print axioms checked_stable

end Silmaril.Machine.Ghidra.Varint.Monotonicity

open Lean Elab Command

-- Check all imported declarations of this topic and the local controls.
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`Silmaril.Machine.Ghidra.Varint.Monotonicity).isPrefixOf mod ||
          (`Silmaril.Proofs.Machine.Ghidra.Varint.Monotonicity).isPrefixOf mod do continue
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    count := count + 1
  if count == 0 then throwError "No declarations audited"
  logInfo m!"Audited {count} declarations"
