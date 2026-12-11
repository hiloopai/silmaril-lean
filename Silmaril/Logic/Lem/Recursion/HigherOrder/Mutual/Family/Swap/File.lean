module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Reconstruct the imported file and group at their original declaration sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
open Core Reconstruction
open scoped Shallow
variable (isa : Bool)

def installation : Elaboration.Installation (previous isa) (scope isa false) (decl false) pub :=
  install (origin isa false) (implementation isa) rfl (shape false) (by cases isa <;> lem_rfl)

def code : Elaboration.Code (previous isa) (jobs isa false) (installation isa).world :=
  .install (installation isa).checked (by cases isa <;> lem_rfl) (.done _)

def typed : Elaboration.TypedFile (Flip.target isa) (imported isa).register (previous isa) (file false)
    (installation isa).world :=
  ⟨"Probe", by lem_rfl, by cases isa <;> lem_rfl, by cases isa <;> decide +kernel,
    (layout isa false).val.val.1, jobs isa false, (issued isa false) ▸ (layout isa false).val.property,
    code isa, fun bad => (bad (by cases isa <;> rfl)).elim⟩

def development : Elaboration.DevelopmentWith (rules (Flip.target isa)) .unit (lib.val ++ decreasing.val) :=
  ⟨_, .refl _, _, _, .cons (imported isa) (.cons (typed isa) (.nil _ _))⟩

def exported (i : Fin 3) : Shallow.Value (development isa) ["Probe", xs.get i] (exports.sig i).scheme :=
  ⟨["Probe", xs.get i], .child (m := (typed isa).finalScope.exports) rfl (by cases isa <;> lem_rfl)
    (.value (by revert i; refine three ?_ ?_ ?_ <;> cases isa <;> lem_rfl)),
    .inr (exports.symbol i), by cases isa <;> exact lookup (origin _ false) (implementation _) i⟩

theorem named (i : Fin 3) (δ : TyEnv (exports.sig i).params.length) :
    (exported isa i).apply δ = @answer .unit false i δ := rfl

theorem targets : letI := (previous isa).types
    ClosedTargets (sides exports.instances (origin isa false).bodies) (development isa).world.runtime :=
  installed (origin isa false) (implementation isa)

def operands := atDeclaration (d := decl false) (origin isa false) (implementation isa)
  rfl (shape false) (by cases isa <;> lem_rfl)

theorem lib_ready : Whole.Ready (alignment (Flip.target isa)) (eraseCode (libCode isa)) :=
  Fin.cases ⟨⟨(relayTree isa).val⟩, congrArg Term.erase (relayTree isa).property, And.intro trivial trivial⟩
    fun i => i.elim0

theorem ready : Whole.Ready (alignment (Flip.target isa)) (eraseCode (code isa)) :=
  Fin.cases ⟨(operands isa).val, (operands isa).property⟩ fun i => i.elim0

theorem reconstructed : ∃ x : Whole.BatchTree (profile (Flip.target isa)) (Flip.target isa)
    (lib.val ++ decreasing.val) (eraseBuild (development isa)), x.Matches (alignment (Flip.target isa)) :=
  (Whole.batch_ready_iff _).mp ⟨build_typed (development isa), lib_ready isa, ready isa, trivial⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap
