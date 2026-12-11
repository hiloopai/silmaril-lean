module

import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Thms
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import Silmaril.Logic.Lem.Development.Examples.Mixed.Thms
import Silmaril.Logic.Lem.Recursion.Examples
meta import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Defs
meta import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Silmaril.Logic.Lem.Recursion.Examples.Defs
meta import Lean.Util.CollectAxioms

/-! # A restricting suffix and a polymorphic mutually recursive group -/

namespace Silmaril.Logic.Lem.Development.Target.SiteTests
open Core
open Elaboration (World Extension)
open Silmaril.Inst (Comorphism)
open Standard.Denotation (Cut)
open Standard.VerifiedTargets (includeImports)

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c)

section Mixed
open Examples.Open Examples.Mixed

private def post := addition.comp (.install _ auxiliary rfl)
private theorem cut : Cut path (.id base) ((Extension.install base input rfl).comp post) :=
  ⟨rfl, fun _ _ => rfl⟩

private def validAt {v : World} (e : Extension base v) (f : Extension imports v) : Prop :=
  ∀ X : B.Mod (c.sig v.frag), E.Solves e X →
    permitted policy e (standard base) ((c.mod _ X).reduct (includeImports e)) →
    (B.I.obj _).Sat X (E.emit (call.map f.hom) (alternate.term.map f.hom))

private theorem surviving (cover : c.ModelExpansive) : validAt E path post := by
  apply (E.primitive_equation_iff cover policy (standard base) cut call alternate.term).mpr
  rintro M _ a _ ⟨_, ⟨⟨I, eq⟩, _⟩, _⟩ δ ρ
  funext x
  exact (congrArg (fun N : Interpretation last.frag =>
    (show Bool from N.terms unary (.inl (.inl (.inr .fresh))) δ x)) eq).symm

private theorem prefix_fails (cover : c.ModelExpansive) : ¬ validAt E first addition := by
  intro good
  obtain ⟨X, eq⟩ := cover _ (rejected .unit)
  have adm := (congrArg (· ∈ (follow policy first (standard base)).admitted) eq).mpr (prefix_admits .unit)
  obtain ⟨hs, hi⟩ := (E.admitted_iff policy first (standard base) X).mp adm
  have he := (E.sat X _ _).mp (good X hs hi)
  change c.mod _ X = _ at eq
  erw [eq, Lem.ToHOL.equation_holds_iff] at he
  exact Bool.false_ne_true (congrFun (he Fin.elim0 (fun i => i.elim0)) false)

private theorem nonempty (cover : c.ModelExpansive) (I : TypeModel) :
    ∃ X : B.Mod (c.sig last.frag), E.Solves path X ∧
      permitted policy path (standard base) ((c.mod _ X).reduct (includeImports path)) ∧
      (c.mod _ X).reduct path.hom = generic base I := by
  obtain ⟨N, h⟩ := bijective.2 ⟨generic base I, ⟨I, rfl⟩, fun _ h => h.elim⟩
  obtain ⟨X, eq⟩ := cover _ N.val
  obtain ⟨hs, hi⟩ := (E.admitted_iff policy path _ X).mp ((congrArg (· ∈ _) eq).mpr N.property)
  refine ⟨X, hs, hi, ?_⟩
  exact (congrArg (Interpretation.reduct path.hom) eq).trans (congrArg Subtype.val h)
end Mixed

open Recursion.Examples.Suffix
private abbrev F := Recursion.builtins.sum sig.fragment

private def out := Compilation.clausesInto
  (fun x y => HOL4.FromLem.Basic.comparison (HOL4.FromLem.Family.generated 1) x y) group (.id F) Hom.left

#guard out.map (fun row => (row.1.val, row.2.params)) == [(0,1), (0,1), (1,1), (1,1)]

private def Result : Prop :=
  ∃ X : B.Mod (c.sig F),
    (c.mod _ X).reduct Hom.left = ⟨TypeModel.unit, @Recursion.builtinModel .unit⟩ ∧
      ∀ row ∈ Compilation.clausesInto E.emit group (.id F) Hom.left, (B.I.obj (c.sig F)).Sat X row.2

private theorem realizes (cover : c.ModelExpansive) : Result E := by
  let _ := TypeModel.unit
  obtain ⟨X, hx⟩ := cover _ ⟨_, group.checkedExtend checked Recursion.builtinModel⟩
  change c.mod F X = _ at hx
  have old : (c.mod F X).reduct Hom.left = ⟨.unit, @Recursion.builtinModel .unit⟩ := by rw [hx]; rfl
  refine ⟨X, old, (E.clauses_iff group (.id F) Hom.left X (by rw [hx]; rfl)).mpr ?_⟩
  rw [hx]
  exact group.checkedExtend_valid checked Recursion.builtinModel

private theorem internal : Result hol := realizes hol Lem.ToHOL.lower_modelExpansive
private theorem qualified : Result (hol4 HOL4.FromLem.Family.generated) :=
  realizes _ (HOL4.FromLem.Family.lower_modelExpansive _)
private theorem pure : Result isabelle := realizes isabelle ToIsabelle.modelExpansive

run_elab do
  for thm in [``surviving, ``prefix_fails, ``nonempty, ``internal, ``qualified, ``pure,
      ``Compilation.basis_iff, ``EquationCompiler.primitive_iff, ``EquationCompiler.primitive_equation_iff,
      ``EquationCompiler.clauses_iff, ``EquationCompiler.recursive_iff, ``EquationCompiler.runtime_clauses,
      ``EquationCompiler.linked_runtime, ``EquationCompiler.qualified_expansion_iff, ``qualified_equation_iff] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Development.Target.SiteTests
