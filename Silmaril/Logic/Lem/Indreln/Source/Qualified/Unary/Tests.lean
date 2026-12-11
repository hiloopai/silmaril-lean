module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Read
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Targets
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Whole
import Silmaril.Logic.Lem.Numeric.Shallow.Defs
meta import Lean.Util.CollectAxioms

/-! # A length-class premise at every natural width -/

namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Tests
open scoped Shallow
open Core
noncomputable section

private def files := lem_files% [
  "rel.lem" => "class (C ''n) val pick : vector bool ''n -> bool end
indreln [R : forall ''n. C ''n => vector bool ''n -> bool]
  intro : forall x. pick x ==> R x
", "client.lem" => "import Rel
module Export = Rel
"]

variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

private def prep := (Shallow.success (Standard.prepare t files.val) (by rcases ht with rfl | rfl <;> lem_rfl)).val
private def opts := over (prep t ht) (checked t)
private def linked := files.link _ _ (opts t ht) (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem linked_ok : Elaboration.linkSourcesWith _ _ (opts t ht) _ = .ok (linked t ht) :=
  files.link_ok _

private abbrev funTy : Numeric.Ty 0 1 := .arr (.vector .bool (.var 0)) .bool
private abbrev profile : Numeric.FamilyProfile := ⟨0, 1, [], .arr (.prod funTy .bool) funTy⟩
private def value :=
  (Shallow.family? (linked t ht).development ["Client", "Export", "R"] profile).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private def job := (CrossTarget.Scheduled.sites (linked t ht).development.files).getLast
  (by rcases ht with rfl | rfl <;> decide +kernel)
private theorem policy_eq : (job t ht).before.rules = some (rules (prep t ht)) :=
  (job t ht).through.rules_eq.symm.trans (linked t ht).development.files.extension.rules_eq
private def c := context (prep t ht) (base (prep t ht)) (job t ht).before (policy_eq t ht)

private def site? : Surface.DeclNode → Option (Surface.Relation × Row)
  | .relations _ [m] [r] => (row? r).map fun a => (m, a.val)
  | _ => none

private def site := (site? (job t ht).decl.val).get (by rcases ht with rfl | rfl <;> lem_rfl)
private def b := (domain? (c t ht) (job t ht).scope.visible (site t ht).1).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
private def u := (guard? (b t ht) (site t ht).2).get (by rcases ht with rfl | rfl <;> lem_rfl)

private def Equation {w : Elaboration.World} {a : Context w} {ns m} {z : Domain a ns m} {r}
    (g : Guard z r) : Prop :=
  letI := w.types
  ∀ ν ok (δ : TyEnv z.base.params.types.length) (y : Val δ (z.need.dict.erase ν)),
    let ds : z.header.Dictionaries ⟨ν, ok⟩ δ := fun i => by cases Fin.eq_zero i; exact y
    z.header.observe ⟨ν, ok⟩ δ (g.family.definitions.model (Compile.model w.runtime)) ds 0 =
      g.method ⟨ν, ok⟩ w.runtime δ ds

private theorem equation {w : Elaboration.World} {a : Context w} {ns m} {z : Domain a ns m} {r}
    (g : Guard z r) (on : w.rules.isSome) : Equation g :=
  fun ν ok δ y => g.value w.runtime (w.dataLaw on) (w.listsLaw on) ⟨ν, ok⟩ δ
    (fun i => by cases Fin.eq_zero i; exact y)

private def Statement :=
  ∀ (ν : Numeric.Assignment 1) ok (δ : TyEnv 0)
    (y : @Val 0 (prep t ht).types δ ((Numeric.Ty.prod funTy .bool).erase ν)),
    (value t ht).apply ν ok δ y = y.1

private theorem agreement : Statement t ht = Equation (u t ht) := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem all_lengths : Statement t ht := by
  have on : (job t ht).before.rules.isSome := by simp [policy_eq]
  exact (agreement t ht).mpr (equation (u t ht) on)

end
run_cmd do
  for n in [``Guard.admitted, ``Guard.value, ``Guard.hol4, ``Guard.isabelle, ``linked_ok, ``all_lengths] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Tests
