module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The ordered group at the parsed declaration and both named exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers
open Core Reconstruction
open scoped Shallow
open Probe (start xs pub)
variable (isa : Bool)

def installation : Elaboration.CheckedInstallation (start isa) (scope isa) decl pub :=
  install (origin isa) (implementation isa) (.refl _) rfl shape (by cases isa <;> lem_rfl)

def code : Elaboration.Code (start isa) (jobs isa) (installation isa).world :=
  .install (installation isa) (by cases isa <;> lem_rfl) (.done _)

def typed : Elaboration.TypedFile (Probe.target isa) [] (start isa) file (installation isa).world :=
  ⟨"Demo", by lem_rfl, rfl, by decide +kernel, (layout isa).val.val.1, jobs isa,
    (issued isa) ▸ (layout isa).val.property, code isa, fun bad => (bad (by cases isa <;> lem_rfl)).elim⟩

def development : Elaboration.DevelopmentWith (rules (Probe.target isa)) .unit source.val :=
  ⟨_, .refl _, _, _, .cons (typed isa) (.nil _ _)⟩

def exported (i : Fin 2) : Shallow.Value (development isa) ["Demo", xs.get i] (exports.sig i).scheme :=
  ⟨["Demo", xs.get i], .child (m := (typed isa).finalScope.exports) rfl (by cases isa <;> lem_rfl)
    (.value (by obtain rfl | rfl := (show i = 0 ∨ i = 1 by omega) <;> cases isa <;> lem_rfl)),
    .inr (exports.symbol i), by cases isa <;> exact lookup (origin _) (implementation _) i⟩

theorem named (δ : TyEnv 1) : Rows ((exported isa 0).apply δ) ((exported isa 1).apply δ) :=
  letI := (start isa).types
  (rows_iff δ (start isa).runtime _).mpr rfl

/-- The bounded evaluator returns the whole exported function of b. -/
theorem bounded (δ : TyEnv 1) (i : Fin 2) (ls : List (δ 0).carrier) :
    letI := (start isa).types
    (demand _).eval (start isa).runtime δ (ls.length + 1) ⟨i,ls⟩ = some ((exported isa i).apply δ ls) :=
  (Option.some_get _).symm

theorem targets : letI := (start isa).types
    ClosedTargets (Family.sides exports.instances (origin isa).matrix.bodies) (development isa).world.runtime :=
  installed (origin isa) (implementation isa)

def operands := Written.atDeclaration (origin isa) (implementation isa) (.refl _) rfl
  shape (by cases isa <;> lem_rfl)

theorem ready : Whole.Ready (Written.alignment (Probe.target isa) .standard) (eraseCode (code isa)) :=
  Fin.cases ⟨(operands isa).val, (operands isa).property⟩ fun i => i.elim0

theorem reconstructed : ∃ x : Whole.BatchTree (Written.profile (Probe.target isa) .standard) (Probe.target isa)
    source.val (eraseBuild (development isa)), x.Matches (Written.alignment (Probe.target isa) .standard) :=
  (Whole.batch_ready_iff _).mp ⟨build_typed (development isa), ready isa, trivial⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers
