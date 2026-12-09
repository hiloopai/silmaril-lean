module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Instr

public section

/-! # Extension instruction typing: the checker decides the judgement

`instrType?` is sound and complete for `HasType`, for every context (in particular for
every subtyping relation `C.sub`). `check` therefore separates three exact classes: a
typed instruction, an instruction in scope that no rule types, and an instruction this
judgement does not cover.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkHandler_iff {C : Ctx} {ts : List BValType} {h : OnClause Spelling.binary} :
    checkHandler C ts h = true ↔ HandlerOk C ts h :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkHandler_iff

theorem instrType?_eq_some_iff {C : Ctx} {i : BInstr} {s : Sig} :
    instrType? C i = some s ↔ HasType C i s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.instrType?_eq_some_iff

/-- The judgement is functional: an instruction has at most one type. -/
theorem hasType_functional {C : Ctx} {i : BInstr} {s t : Sig}
    (hs : HasType C i s) (ht : HasType C i t) : s = t := by
  rw [← instrType?_eq_some_iff] at hs ht; simpa [hs] using ht

theorem inScope_iff {i : BInstr} : inScope i = true ↔ InScope i := by
  cases i <;> simp [inScope, InScope]

theorem hasType_inScope {C : Ctx} {i : BInstr} {s : Sig} (h : HasType C i s) : InScope i := by
  cases h <;> trivial

/-- Out-of-scope instructions get no type from the checker. -/
theorem instrType?_of_not_inScope {C : Ctx} {i : BInstr} (h : inScope i = false) :
    instrType? C i = none := by
  cases i <;> simp_all [inScope, instrType?]

theorem check_ok_iff {C : Ctx} {i : BInstr} {s : Sig} : check C i = .ok s ↔ HasType C i s := by
  rw [← instrType?_eq_some_iff]; unfold check
  split <;> (try split) <;> simp_all [instrType?_of_not_inScope]

theorem check_outOfScope_iff {C : Ctx} {i : BInstr} : check C i = .outOfScope ↔ ¬ InScope i := by
  rw [← inScope_iff]; unfold check; split <;> (try split) <;> simp_all

theorem check_invalid_iff {C : Ctx} {i : BInstr} :
    check C i = .invalid ↔ InScope i ∧ ∀ s, ¬ HasType C i s := by
  simp only [← instrType?_eq_some_iff, ← inScope_iff]
  unfold check; split <;> (try split) <;> simp_all

end Silmaril.Wasm.Wax.Full.Validate
