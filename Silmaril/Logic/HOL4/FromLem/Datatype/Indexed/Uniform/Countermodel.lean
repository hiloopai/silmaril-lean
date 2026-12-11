module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform.History
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The compiled client equations alone do not imply the match law -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform.Countermodel

open Lem
open Development.Target (hol4)
open Lem.Standard.VerifiedTargets (includeImports restore restore_free)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] before src

/-- Only unary Boolean predicates on width-two Vine roots are replaced. -/
def outerPredicate {n : Nat} : Core.Ty n → Bool
  | .arr (.named c w _) .bool => c.modulePath == ["Vine"] && c.name == "vine" && List.ofFn w == [2]
  | _ => false

def miss {F : Core.Fragment} (I : Core.Interpretation F) : Core.Interpretation F :=
  letI := I.types
  ⟨I.types, fun s c δ => if outerPredicate s.body then (s.body.denote δ).point else I.terms s c δ⟩

/-- Change the primitive table and recompute the ordinary definitions. -/
noncomputable def model := restore before.development.files.extension
  (miss ((Development.runtime sw).reduct (includeImports before.development.files.extension)))

def bools : Core.TyEnv 1 := fun _ => ⟨Bool, false⟩

theorem grow (δ : Core.TyEnv 1) : model.terms _ src.plant δ = src.grow δ := by lem_rfl

theorem missed : model.terms _ src.read bools false (model.terms _ src.plant bools false true) = false := by
  lem_rfl

theorem solves (V : Family.Supply) : (hol4 V).Solves before.development.files.extension model :=
  ((hol4 V).admitted_iff _ _ _ _).mp (restore_free _ _).1 |>.1

theorem fails (V : Family.Supply) : ¬Family.family.holds model (equation src V) := by
  intro ok
  exact Bool.false_ne_true (missed.symm.trans ((equation_iff src V model.terms).mp ok bools false false true))

open Lem.Datatype
open ToIsabelle.Variant.Indexed.Example (vine)
open ToIsabelle.Variant.Indexed.Uniform (S)
open ToIsabelle.Variant.Indexed.Uniform.Source (rise)
attribute [local irreducible] model ToIsabelle.Variant.Indexed.Example.g
private abbrev ν : Sizes (S.heads vine).numArity := fun _ => 2
private abbrev δ : Core.TyEnv (S.heads vine).arity := fun _ => ⟨Bool, false⟩

private def hit := Core.Term.app (Indreln.Binders.global ((link before exports.layout) _ (.op vine rise ν .test)))
  (Elimination.node (link before exports.layout) vine ν rise)

private def point {F n} {Γ : Core.Ctx n 1} (M : Core.Interpretation F) (t : Core.Term F Γ .bool)
    (θ : Core.TyEnv n) : Bool :=
  letI := M.types
  t.eval M.terms θ fun i => ((Γ i).denote θ).point

private theorem no_hit : point model hit δ = false := by lem_rfl

/-- The required positive tag equation for `Rise` rules out this model. -/
theorem rejected (V : Family.Supply) : ¬Elimination.Laws (link before exports.layout) V model := by
  intro ok
  have yes : point model hit δ = true := (Basic.comparison_iff ..).mp (ok.test vine ν rise rise) δ _
  exact Bool.false_ne_true (no_hit.symm.trans yes)

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform.Countermodel
