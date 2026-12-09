module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Thms

public section

/-! # Module checker: proof of the `ok` characterization -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem checkModule_ok_iff {m : Module} {cd : Bool} :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧ checkCovered m cd = .ok () := by
  simp only [checkModule, show moduleUncovered m = none by simp [moduleUncovered, uncovered?_eq_none]]
  by_cases h : (!cd && m.proposals.contains .customDescriptors) = true
  · simp only [h, ite_true, reduceCtorEq, false_iff, not_and]
    simp_all
  · simp only [h, Bool.false_eq_true, ite_false]
    simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
    split <;> simp_all

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
