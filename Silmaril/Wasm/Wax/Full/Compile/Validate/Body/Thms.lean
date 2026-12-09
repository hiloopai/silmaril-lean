module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Thms

public section

/-! # Body checker: scope classes and agreement with the instruction judgements

What is proved here, and nothing more:

* **Coverage.** Every instruction of the binary target is covered (`covered_all`). The
  out-of-scope class of `checkBody` is exactly "some instruction is not covered"
  (`checkBody_outOfScope_iff`), which is decided syntactically, so it is empty today
  (`checkBody_ne_outOfScope`). A rejection is always `invalid`.
* **Extension steps.** On an extension instruction the checker's step is exactly its
  `HasType` type, applied to the stack: it pops the operands with subtyping and pushes the
  results (`checkInstr_of_hasType`). If no type exists, the step fails
  (`checkInstr_of_not_hasType`).
* **Ordinary steps.** On an ordinary instruction of fixed type the step is `plainType?`'s
  type (`checkInstr_plain`).

There is no completeness or soundness theorem of `checkSeq` against a declarative
sequence typing.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem covered_all (i : BInstr) : covered i = true := by
  cases i
  case ifAnnotation c _ _ => exact (c : Empty).elim
  case sugar w _ _ => exact (w : Empty).elim
  all_goals rfl

theorem uncovered?_eq_none (b : List BInstr) : uncovered? b = none := by
  simp [uncovered?, covered_all]

theorem checkBody_outOfScope_iff {C : Ctx} {n : Nat} {b : List BInstr} :
    (∃ w, checkBody C n b = .error (.outOfScope w)) ↔ ∃ i ∈ preorderList b, covered i = false := by
  simp only [covered_all]
  simp only [checkBody, uncovered?_eq_none, Bool.true_eq_false, and_false, exists_false,
    iff_false, not_exists]
  intro w; split <;> simp

theorem checkBody_ne_outOfScope (C : Ctx) (n : Nat) (b : List BInstr) (w : String) :
    checkBody C n b ≠ .error (.outOfScope w) :=
  fun h => by simpa [covered_all] using checkBody_outOfScope_iff.mp ⟨w, h⟩

/-- The step of an extension instruction is its `instrType?` type. -/
theorem checkInstr_ext {C : Ctx} {s : St} {i : BInstr} (h : inScope i = true) :
    checkInstr C s i = match instrType? C i with
      | some sig => C.apply sig s
      | none => bad "invalid extension instruction" := by
  cases i <;> simp_all [inScope, checkInstr, checkFlat] <;> rfl

theorem checkInstr_of_hasType {C : Ctx} {s : St} {i : BInstr} {sig : Sig}
    (h : HasType C i sig) : checkInstr C s i = C.apply sig s := by
  rw [checkInstr_ext (inScope_iff.mpr (hasType_inScope h)), instrType?_eq_some_iff.mpr h]

theorem checkInstr_of_not_hasType {C : Ctx} {s : St} {i : BInstr} (hs : InScope i)
    (h : ∀ sig, ¬ HasType C i sig) :
    checkInstr C s i = bad "invalid extension instruction" := by
  rw [checkInstr_ext (inScope_iff.mpr hs)]
  cases e : instrType? C i with
  | none => rfl
  | some sig => exact absurd (instrType?_eq_some_iff.mp e) (h sig)

/-- The step of an ordinary instruction of fixed type is its `plainType?` type. -/
theorem checkInstr_plain {C : Ctx} {s : St} {i : BInstr} (h : plainScope i = true) :
    checkInstr C s i = match plainType? C i with
      | some sig => C.apply sig s
      | none => bad "invalid instruction" := by
  cases i <;> simp_all [plainScope, checkInstr, checkFlat, inScope] <;> rfl

end Silmaril.Wasm.Wax.Full.Validate
