module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Supply the group to the original file and recover both named functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe
open Core Reconstruction
open scoped Shallow
variable (isa : Bool) (c : Case) (valid : c ≠ .cycle)

def installation : Elaboration.CheckedInstallation (start isa) (scope isa c) (decl c) pub :=
  install (origin isa c) (implementation isa c valid) (.refl _) rfl (shape c) (by cases isa <;> lem_rfl)

def code : Elaboration.Code (start isa) (jobs isa c) (installation isa c valid).world :=
  .install (installation isa c valid) (by cases isa <;> cases c <;> lem_rfl) (.done _)

def typed : Elaboration.TypedFile (target isa) [] (start isa) (file c) (installation isa c valid).world :=
  ⟨"Clauses", by cases c <;> lem_rfl, rfl, by cases c <;> decide +kernel, (layout isa c).val.val.1,
    jobs isa c, (issued isa c) ▸ (layout isa c).val.property, code isa c valid,
    fun bad => (bad (by cases c <;> cases isa <;> lem_rfl)).elim⟩

def development : Elaboration.DevelopmentWith (rules (target isa)) .unit [file c] :=
  ⟨_, .refl _, _, _, .cons (typed isa c valid) (.nil _ _)⟩

def exported (i : Fin 2) : Shallow.Value (development isa c valid) ["Clauses", xs.get i] (exports.sig i).scheme :=
  ⟨["Clauses", xs.get i], .child (m := (typed isa c valid).finalScope.exports) rfl (by cases isa <;> cases c <;> lem_rfl)
    (.value (by obtain rfl | rfl := (show i = 0 ∨ i = 1 by omega) <;> cases isa <;> cases c <;> lem_rfl)),
    .inr (exports.symbol i), by cases isa <;> cases c <;> exact lookup (origin _ _) (implementation _ _ valid) i⟩

theorem named (i : Fin 2) (δ : TyEnv 0) : (exported isa c valid i).apply δ = answer c false i := rfl

theorem original (a b : Bool) :
    (exported isa .given (by decide) 0).apply Fin.elim0 a b = (a && b) ∧
    (exported isa .given (by decide) 1).apply Fin.elim0 a b = (!a && b) :=
  ⟨rfl, rfl⟩

/-- On this input the later wildcard would yield the opposite answer. -/
theorem overlap :
    (exported isa .ordered (by decide) 0).apply Fin.elim0 false true = false ∧
    (exported isa .ordered (by decide) 1).apply Fin.elim0 true false = true :=
  ⟨rfl, rfl⟩

theorem targets : letI := (start isa).types
    ClosedTargets (Family.sides exports.instances (origin isa c).matrix.bodies) (development isa c valid).world.runtime :=
  installed (origin isa c) (implementation isa c valid)

def operands := Written.atDeclaration (origin isa c) (implementation isa c valid) (.refl _) rfl
  (shape c) (by cases isa <;> lem_rfl)

theorem ready : Whole.Ready (Written.alignment (target isa) .standard) (eraseCode (code isa c valid)) :=
  Fin.cases ⟨(operands isa c valid).val, (operands isa c valid).property⟩ fun i => i.elim0

theorem reconstructed : ∃ x : Whole.BatchTree (Written.profile (target isa) .standard) (target isa)
    [file c] (eraseBuild (development isa c valid)), x.Matches (Written.alignment (target isa) .standard) :=
  (Whole.batch_ready_iff _).mp ⟨build_typed (development isa c valid), ready isa c valid, trivial⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe
