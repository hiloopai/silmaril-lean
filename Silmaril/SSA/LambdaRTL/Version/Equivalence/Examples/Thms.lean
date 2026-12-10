module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples.Defs
import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Examples.Loops

/-! Regression cases for the common input, the final-store projection, and partiality. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples

-- Execute the original and generated forward tables, including their internal jumps.
example : execute opt overwrite input = some (5, .word 1) := by decide
example : execute opt (versionTop overwrite) expanded = some (5, .word 1) := by decide
example : overwrite.evalSSA opt input = some (5, .word 0) := by decide

-- Dropping the pair law can make a newly inserted tuple decoder fail.
example : execute { opt with unpair := fun _ => none } (versionTop overwrite) expanded = none := by decide
example : execute { opt with unpair := fun _ => none } overwrite input = some (5, .word 1) := by decide

example : execute opt invalid input = none := by decide
example : execute opt (versionTop invalid) expanded = none := by decide

def unchanged : Region ℕ ℕ Unit := .br 5 .unit
def cleared : Region ℕ ℕ Unit := .let1 0 (.val .unit) unchanged

/-- The pointwise quotient hides dead writes in every lawful monad. -/
theorem dead_write {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type} :
    ((rtl ℕ ℕ M α).agrees Unit).r unchanged cleared := by
  intro m σ
  simp [rtl, unchanged, cleared, Region.evalObs, Region.evalRTL, Op.eval, Val.eval, obs]

/-- A final-register observation can distinguish the same programs. -/
theorem final_store_distinguishes :
    unchanged.evalRTL opt (fun _ => .word 2) ≠ cleared.evalRTL opt (fun _ => .word 2) := by
  intro h
  have := congrArg (Option.map (fun e : Structured.Transfer ℕ ℕ Value => e.2.2 0)) h
  nomatch this

/-- Versioning discards the raw RTL context. -/
theorem version_not_injective :
    ¬ Function.Injective (Institution.Judgement.version (V := ℕ) (L := ℕ) (F := Unit)) := by
  intro h
  have eq := h (a₁ := ⟨∅, unchanged, cleared⟩) (a₂ := ⟨{0}, unchanged, cleared⟩) rfl
  simpa using congrArg Institution.Judgement.ctx eq

/-- The diagonal identifies two independent inputs. -/
example (σ : ℕ → Value) :
    openInput.lhs.evalSSA opt (σ ∘ Prod.fst) = openInput.rhs.evalSSA opt (σ ∘ Prod.fst) := rfl

theorem openInput_distinct :
    openInput.lhs.evalSSA opt expanded ≠ openInput.rhs.evalSSA opt expanded := by decide

/-- No normalized source implements a read of register (0, 1) at every expanded input. -/
theorem nonzero_not_representable (r : Region ℕ ℕ Unit) :
    ¬ ∀ ρ, (versionTop r).evalSSA opt ρ = openInput.rhs.evalSSA opt ρ := by
  intro h
  have eq := ((h (input ∘ Prod.fst)).symm.trans ((normalize r).eval_zero opt expanded input (fun _ => rfl)).symm)
  exact openInput_distinct (eq.trans (h expanded))

/-- Shared-support lowering retains the distinction at some original store. -/
example : ¬ ∀ σ, (Judgements.lower openInput).lhs.evalObs opt σ =
    (Judgements.lower openInput).rhs.evalObs opt σ := by
  rw [Judgements.lower_sat Eq opt]
  exact fun h => openInput_distinct (h expanded)

/-- A binder at depth one with version 17, outside the syntactic image. -/
def alternate : Lexical ℕ ℕ Unit :=
  ⟨.let1 (0, 17) (.val (.var (0, 0))) (.br 5 (.var (0, 17))), {(0, 0)},
    by simp, by simp [Region.IsSSA, Op.fv, Val.fv]⟩

example : ((ssa ℕ ℕ Option Value).agrees Unit).r (normalize (lower alternate)) alternate := by
  intro m σ
  exact ((forward ℕ ℕ Option Value).correct m _ σ).trans ((backward ℕ ℕ Option Value).correct m alternate σ)

theorem increment_returns : Structured.Returns part incrementLoop input (5, .word 1) :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Examples.increment_returns

theorem increment_lexical : incrementLoop.evalSSA part input = Part.none :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Examples.increment_lexical

/-- Two invocations with different live-in values. -/
theorem increment_compiled :
    (Structured.versionTop incrementLoop).evalSSA part expanded = Part.some (5, .word 1) := by
  rw [Structured.versionTop_evalSSA part part_pairs incrementLoop input expanded (fun _ => rfl)]
  exact Part.eq_some_iff.mpr ((Structured.returns_iff _ _ _ _).mp increment_returns)

example : Structured.Returns part (Structured.versionTop incrementLoop) expanded (5, .word 1) :=
  (Structured.returns_versionTop_iff part _ input _ part_pairs expanded (fun _ => rfl)).mpr increment_returns

theorem forever_none : Structured.execute part forever input = Part.none :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Examples.forever_none

example : ∀ b, ¬ Structured.Returns part (Structured.versionTop forever) expanded b := by
  rw [Structured.no_return_iff, Structured.execute_versionTop part part_pairs]
  exact forever_none

example : ∀ b, ¬ Structured.Returns part (.ofAcyclic invalid) input b := by
  rw [Structured.no_return_iff, Structured.execute_eq_evalObs, Loop.Region.evalObs_ofAcyclic]
  simp [invalid, Region.evalObs, Region.evalRTL, Op.eval, Val.eval, part, model]

open CategoryTheory

/-- Refinement in the flat order on partial computations. -/
example :
    (inCoIns (Structured.opIso ℕ ℕ Part Value (· ≤ ·))).trans
        (inCoIns ((Structured.ssaExecution ℕ ℕ Part Value).iso (· ≤ ·))) =
      (inCoIns ((Structured.rtlExecution ℕ ℕ Part Value).iso (· ≤ ·))).trans
        (inCoIns (Structured.denIso ℕ ℕ Part Value (· ≤ ·))) := by
  exact congrArg inCoIns (Structured.square ℕ ℕ Part Value (· ≤ ·))

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples
