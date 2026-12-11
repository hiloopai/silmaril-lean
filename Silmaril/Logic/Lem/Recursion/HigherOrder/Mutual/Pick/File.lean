module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Written
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The checked file, its two exports and the exact original operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
open Core Reconstruction
open scoped Shallow
variable (isa : Bool)

def installation : Elaboration.Installation (previous isa) (scope isa false) (decl false) pub :=
  (origin isa false).install (program isa) rfl (both false) (by cases isa <;> lem_rfl)

def applyTree :=
  (Expression.Read.ordinary? (start isa) (before isa false).visible (ps := Flip.sig.params)
    [] Fin.elim0 rhs.val (applyTerm isa)).get (by cases isa <;> lem_rfl)

def code : Elaboration.Code (start isa) (jobs isa false) (installation isa).world :=
  let u := applyTree isa
  have ok := Eq.mp (congrArg (fun a => Elaboration.Admitted (start isa) (before isa false).visible rhs.val none a.1 a.2)
    (inferred isa false)) (checkedApply isa false).val.agrees
  .defn Flip.sig ⟨applyTerm isa, u.property ▸ u.val.ordinary_lowers⟩ ok ⟨rfl, rfl⟩
    (.install (installation isa).checked (by cases isa <;> lem_rfl) (.done _))

def typed : Elaboration.TypedFile (Flip.target isa) [] (start isa) (file false) (installation isa).world :=
  ⟨"Pick", by lem_rfl, rfl, by decide +kernel, (layout isa false).val.val.1, jobs isa false,
    (issued isa false) ▸ (layout isa false).val.property, code isa, fun bad => (bad rfl).elim⟩

def development : Elaboration.DevelopmentWith (rules (Flip.target isa)) .unit decreasing.val :=
  ⟨_, .refl _, _, _, .cons (typed isa) (.nil _ _)⟩

def exported (i : Fin 2) : Shallow.Value (development isa) ["Pick", xs.get i] (sig.scheme i) :=
  ⟨["Pick", xs.get i], .child (m := (typed isa).finalScope.exports) rfl (by cases isa <;> lem_rfl)
    (.value (by revert i; refine Fin.forall_fin_two.mpr ?_; constructor <;> cases isa <;> lem_rfl)),
    .inr (.fn i), by cases isa <;> exact (origin _ false).lookup (program _) i⟩

def values (δ : TyEnv 1) : @Table .unit _ _ sig δ Id := fun z => (exported isa z.1).apply δ z.2

theorem equation_iff (δ : TyEnv 1) (f : @Table .unit _ _ sig δ Id) :
    (origin isa false).denote (previous isa).runtime δ f = f ↔ f = values isa δ :=
  (origin isa false).solution_iff (previous isa).runtime δ rfl rfl ((program isa).runtime δ) f

theorem result (δ : TyEnv 1) : values isa δ = picks false :=
  (unique isa (start isa).runtime δ _).mp ((equation_iff isa δ _).mpr rfl)

theorem targets : letI := (previous isa).types
    ClosedTargets (sides (origin isa false).bodies) (development isa).world.runtime :=
  (origin isa false).installed (program isa)

def operands : Whole.Installation (Written.Contract (Flip.target isa)) (installation isa).extension
    (scope isa false) (decl false) pub :=
  Written.certified (span := (decl false).span) (ts := .all) (origin isa false) (program isa)
    rfl (by cases isa <;> lem_rfl)

theorem ready : Whole.Ready (Written.alignment (Flip.target isa)) (eraseCode (code isa)) :=
  Fin.cases ⟨⟨(applyTree isa).val⟩, congrArg Term.erase (applyTree isa).property, And.intro trivial trivial⟩
    (Fin.cases ⟨operands isa, .group (span := (decl false).span) (ts := .all)
      (origin isa false) (program isa) rfl (by cases isa <;> lem_rfl)⟩ fun i => i.elim0)

theorem reconstructed : ∃ x : Whole.BatchTree (Written.profile (Flip.target isa)) (Flip.target isa) decreasing.val
    (eraseBuild (development isa)), x.Matches (Written.alignment (Flip.target isa)) :=
  (Whole.batch_ready_iff _).mp ⟨build_typed (development isa), ready isa, trivial⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
