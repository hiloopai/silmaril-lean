module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Module

public section

/-! # Module checker: verdict classes

* `checkModule_outOfScope_iff`: out of scope exactly when an expression uses an
  uncovered instruction. Since every instruction is covered, this never happens
  (`checkModule_ne_outOfScope`).
* `checkModule_ok_iff`: `ok` is exactly two things:
  - the custom-descriptors gate passes;
  - every check of `checkCovered` passes: types, declarations, segments, exports, start,
    and the body of each function under `checkBody`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem moduleUncovered_eq_none (m : Module) : moduleUncovered m = none := by
  simp [moduleUncovered, uncovered?_eq_none]

theorem checkModule_outOfScope_iff {m : Module} {cd : Bool} :
    (∃ w, checkModule m cd = .outOfScope w) ↔ ∃ e ∈ moduleExprs m, (uncovered? e).isSome := by
  simp only [uncovered?_eq_none, Option.isSome_none, Bool.false_eq_true, and_false, exists_false,
    iff_false, not_exists]
  intro w; simp only [checkModule, moduleUncovered_eq_none]; split <;> (try split) <;> simp

theorem checkModule_ne_outOfScope (m : Module) (cd : Bool) (w : String) :
    checkModule m cd ≠ .outOfScope w :=
  fun h => by simpa [uncovered?_eq_none] using checkModule_outOfScope_iff.mp ⟨w, h⟩

theorem checkModule_ok_iff {m : Module} {cd : Bool} :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧ checkCovered m cd = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff

end Silmaril.Wasm.Wax.Full.Validate
