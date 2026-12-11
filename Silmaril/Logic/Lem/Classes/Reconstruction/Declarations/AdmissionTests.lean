module

import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Admission
import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Lean.Util.CollectAxioms

/-! # One target model for imported instances and a qualified Lem client -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Client
open CrossTarget
open scoped Shallow
set_option maxRecDepth 16384

def extra := lem_files% [
  "use.lem" => "open import Base Client
    let read x = test x
    assert a : read true
    assert b : read false"]

def b (isa : Bool) := extra.resume (Examples.project isa) (by cases isa <;> lem_rfl)

theorem resumed (isa : Bool) : Standard.linkAfter (Examples.project isa) _ = .ok (b isa) :=
  extra.resume_ok _ _

-- The client value is inferred with one dictionary parameter.
def tags (isa : Bool) := (Scheduled.sites (Spine.standard (b isa)).development.files).map
  fun a => (a.decl.val matches .classDef .. | .instanceDef ..,
    ((Classes.Reconstruction.Whole.read? (b isa).prepared.classes a.install.extension a.scope
      a.decl a.pub a.rules a.types).map fun g => g.1.needs.length))

theorem observed (isa : Bool) : tags isa = List.replicate 6 (true, none) ++ [(false, some 1)] := by
  cases isa <;> lem_rfl

open Lem.Reconstruction.Expression.Read.Combined
open Standard.Denotation.Whole (Justified fresh_at unionReader valueReader)
open Lem.Reconstruction.Whole (BatchTree build_ready_iff)

abbrev p (isa : Bool) := (b isa).prepared
abbrev batch (isa : Bool) := (b isa).development
abbrev align (isa : Bool) := Guarded.alignment (p isa) (classLaw (p isa).classes)

theorem exactSource (isa : Bool) :
    ∃ x : BatchTree (Guarded.profile (p isa) (classContract (p isa).classes)) (p isa).rules.target
      (b isa).source.inputs (Lem.Reconstruction.eraseBuild (batch isa)), x.Matches (align isa) :=
  (Guarded.reader _ (classReader (p isa)) 512).covers _ rfl rfl (by cases isa <;> lem_rfl)

-- Standard also accepts specifications. Its overlap condition concerns the same plan and trees.
def withValues {t} (s : Standard.Prepared t) :=
  Guarded.reader s (unionReader (inputReader s Development.freshReference) (valueReader s (fresh_at _))
    (fun _ h k _ => (not_values h k).elim)) 512

theorem accepts (isa : Bool) :
    ((withValues (p isa)).files? (batch isa).files rfl rfl).isSome := by
  cases isa <;> lem_rfl

open Development Development.Target Standard.VerifiedTargets
open Elaboration (World)
open Core
abbrev start (isa : Bool) := World.start (p isa).rules (p isa).types
abbrev extension (isa : Bool) := (batch isa).files.extension

def claim (isa pos : Bool) := Shallow.namedClaim (batch isa) ["Use", if pos then "a" else "b"]
  (by cases isa <;> cases pos <;> lem_rfl)

theorem value (isa pos : Bool) : (claim isa pos).claim.run = pos := by
  cases isa <;> cases pos <;> lem_rfl

attribute [local irreducible] b

theorem justified (isa : Bool) (P : InstallPolicy) (C : Development.Contract (start isa).frag) :
    Justified (align isa) (classMeaning (p isa).classes) (batch isa) P ∧
      Function.Bijective (inclusion P (extension isa) C).reduct :=
  class_batch (p isa) (batch isa) P C ((build_ready_iff _).mpr (exactSource isa))

theorem assignment (isa : Bool) (P : InstallPolicy) C (M : (Development.Signature.mk (start isa) C).Model) :
    ∃! I : Interpretation (Imports (extension isa)), permitted P (extension isa) C I ∧
      (restore (extension isa) I).reduct (extension isa).hom = M.val :=
  Standard.Denotation.Whole.assignment P _ C (justified isa P C).2 M

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
    (E : EquationCompiler c)

-- Both claims must be read in the same model as every installed dictionary.
def Result (isa : Bool) : Prop :=
  ∃ X : B.Mod (c.sig (batch isa).world.frag),
    let N : Interpretation (batch isa).world.frag := c.mod _ X
    E.Solves (extension isa) X ∧ N = runtime (batch isa).world ∧
    (∀ a ∈ Scheduled.sites (batch isa).files,
      ∃ x : Lem.Reconstruction.Whole.Installation (classContract (p isa).classes)
          a.install.extension a.scope a.decl a.pub,
        classLaw (p isa).classes x ∧ classMeaning (p isa).classes x (N.reduct a.suffix.hom) ∧
        ∀ on (g : Evidence (p isa).classes on a.install.extension a.scope a.decl a.pub),
          g.Agrees (N.reduct a.suffix.hom)) ∧
    ∀ pos, (B.I.obj _).Sat X (c.sen _ (assertion (claim isa pos).claim)) ↔ pos = true

theorem truth (isa pos : Bool) (X : B.Mod (c.sig (batch isa).world.frag))
    (eq : c.mod _ X = runtime (batch isa).world) :
    (B.I.obj _).Sat X (c.sen _ (assertion (claim isa pos).claim)) ↔ pos = true :=
  let q := (claim isa pos).claim
  (((c.ρ.app _).sat X _).trans (iff_of_eq (congrArg (assertion q).holds eq))).trans
    ((assertion_iff q _).trans (iff_of_eq (congrArg (· = true) (value isa pos))))

theorem result (expands : c.ModelExpansive) (isa : Bool) : Result E isa :=
  (class_target (p isa) (batch isa) E expands ((build_ready_iff _).mpr (exactSource isa))).elim fun X h =>
    ⟨X, h.1, h.2.1, h.2.2, fun pos => truth isa pos X h.2.1⟩

theorem hol4Case (V : HOL4.FromLem.Family.Supply) : Result (hol4 V) false :=
  result _ (HOL4.FromLem.Family.lower_modelExpansive V) false

theorem isabelleCase : Result isabelle true :=
  result _ ToIsabelle.modelExpansive true

run_elab do
  for name in [``inputReader, ``input_iff, ``not_values, ``not_qualified, ``classReader, ``class_input_iff,
      ``class_inputWith_iff, ``no_batches, ``class_batch, ``class_target, ``resumed, ``observed, ``exactSource, ``accepts,
      ``assignment, ``hol4Case, ``isabelleCase] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Client
