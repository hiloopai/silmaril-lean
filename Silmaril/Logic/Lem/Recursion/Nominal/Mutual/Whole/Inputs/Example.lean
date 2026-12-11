module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Read
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # One input table and target model for the whole three-file mutual traversal -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Example
open Elaboration Core Standard.Denotation.Whole
open Development.Target Standard.VerifiedTargets
open scoped Shallow
set_option maxRecDepth 65000
variable (isa : Bool)

abbrev dev := (Written.Example.checked isa).development
abbrev a := Mutual.Example.prepared isa
abbrev rule := alignment (a isa).groups (Mutual.Example.target isa)
abbrev law : Meaning (profile (a isa).groups (Mutual.Example.target isa)).install :=
  batchMeaning (a isa).groups (Mutual.Example.target isa)

theorem covered :
    ∃ x : Reconstruction.Whole.BatchTree (profile (a isa).groups (Mutual.Example.target isa))
      (Mutual.Example.target isa) Mutual.Example.inputs.val (Reconstruction.eraseBuild (dev isa)),
      x.Matches (withInputLaw (rule isa) (law isa) Development.pinned) :=
  (pinnedReader (a isa)).covers _ rfl (by cases isa <;> lem_rfl)

private theorem justify {reg w fs t} {g : Datatype.Adapter.Prepared} (b : Build t reg w fs)
    (ok : ∃ x : Reconstruction.Whole.BatchTree (profile g t) t fs (Reconstruction.eraseBuild b),
      x.Matches (withInputLaw (alignment g t) (batchMeaning g t) Development.pinned)) :
    Justified (alignment g t) (batchMeaning g t) b Development.pinned :=
  ok.elim fun x h => matched x h

theorem justified : Justified (rule isa) (law isa) (dev isa) Development.pinned :=
  justify (dev isa) (covered isa)

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c)

/-- Both the constructor allocation and the recursive functions
refer to one candidate in the final signature. -/
def Joint {reg w fs t} (groups : Datatype.Adapter.Prepared) (b : Build t reg w fs) : Prop :=
  let e := b.files.extension
  ∃! I : Interpretation (Imports e),
    permitted Development.pinned e (Development.fixed w) I ∧
    (restore e I).reduct e.hom = Development.runtime w ∧
    ∃ X : B.Mod (c.sig b.world.frag),
      let N : Interpretation b.world.frag := c.mod _ X
      E.Solves e X ∧ N.reduct (includeImports e) = I ∧
      ∀ j ∈ CrossTarget.Scheduled.sites b.files,
        ∃ x : Reconstruction.Whole.Installation (profile groups t).install
          j.install.extension j.scope j.decl j.pub,
          (alignment groups t).install x ∧ batchMeaning groups t x (N.reduct j.suffix.hom)

theorem joint {reg w fs t} {groups : Datatype.Adapter.Prepared} {b : Build t reg w fs}
    (ok : Justified (alignment groups t) (batchMeaning groups t) b Development.pinned)
    (expand : c.ModelExpansive) : Joint E groups b :=
  ok.joint E expand (Development.fixed w) (Development.pinned_bijective _ _ (Development.no_laws _))
    ⟨Development.runtime w, rfl, fun _ h => h.elim⟩

theorem hol4Case (V : HOL4.FromLem.Family.Supply) : Joint (hol4 V) (a false).groups (dev false) :=
  joint _ (justified false) (HOL4.FromLem.Family.lower_modelExpansive V)

theorem isabelleCase : Joint isabelle (a true).groups (dev true) :=
  joint _ (justified true) ToIsabelle.modelExpansive

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Example
