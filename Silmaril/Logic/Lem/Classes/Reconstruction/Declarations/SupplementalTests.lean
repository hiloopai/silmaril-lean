module

import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Admission
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Models
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A polymorphic method under two competing copies of Standard -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.SupplementalTests
open Elaboration
open Lem.Reconstruction.Expression.Read.Combined
open Lem.Reconstruction.Whole (Bundle JobResult)
open scoped Shallow
set_option maxRecDepth 48000

def files := lem_files% [
  "base.lem" => "class (C 'a) val keep : 'a -> bool end
    instance (C bool) let keep b = b end
    let inline {hol} keep x = false",
  "client.lem" => "open import Base
    class (D 'a) val test : 'a -> bool end
    default_instance forall 'a. C 'a => (D 'a)
      let test b = match keep b with true -> true | false -> false end
    end
    val see : forall 'a. D 'a => 'a -> bool
    let see x = test x
    assert direct : keep true
    assert yes : see true
    assert no : see false"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def prep (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) files.val) (by cases isa <;> lem_rfl)).val

-- Identical rules and carriers keep inclusion from distinguishing the
-- two copies. The actual history records only the first one.
abbrev policy {t} (p : Standard.Prepared t) := p.rules.union p.rules rfl
def inc {t} (p : Standard.Prepared t) (left : Bool) : Component p.rules (policy p) p.types :=
  if left then .left rfl else .right rfl
def hooks {t} (p : Standard.Prepared t) :=
  (p.adapter _ (inc p true)).orElse (p.adapter _ (inc p false))
def source (isa : Bool) :=
  files.link _ _ (hooks (prep isa)) (by cases isa <;> lem_rfl)

open Standard.Denotation.Whole (unionReader Meaning qualifiedMeaningWith inputLaw Justified)
open Lem.Reconstruction.Whole (Contract)
open Classes.Reconstruction.Whole (withSignatures contractWith)
open Development (InstallPolicy)
open CrossTarget.Scheduled

abbrev decls {t} (p : Standard.Prepared t) (left : Bool) := p.classes.trans (inc p left)
abbrev lang {t} (p : Standard.Prepared t) (left : Bool) :=
  Classes.Reconstruction.Whole.Under.profile p (inc p left)
abbrev contracts {t} (p : Standard.Prepared t) (left : Bool) : Contract :=
  Contract.union (contract (decls p left)) (Contract.union
    (Classes.Reconstruction.Whole.Specification.contract (decls p left)) (contractWith (decls p left) (lang p left)))
abbrev meanings {t} (p : Standard.Prepared t) (left : Bool) : Meaning (contracts p left) :=
  Meaning.union (interpretation (decls p left)) (Meaning.union
    (Classes.Reconstruction.Whole.Specification.meaning (decls p left))
    (qualifiedMeaningWith (decls p left) (lang p left)))

def reader {t} (p : Standard.Prepared t) (P : InstallPolicy) (left : Bool) :=
  let i := inc p left
  let all := Bundle.ofInstall (unionReader (inputReaderWith p i P (hooks := hooks p))
    (withSignatures P (Classes.Reconstruction.Whole.Under.install p i 32 (hooks := hooks p)) 32)
    (fun _ h k _ => (not_signed h k).elim))
  Guarded.readerWith p i all.install 32 (hooks := hooks p)

abbrev batch (isa : Bool) := (source isa).development

def results (P : InstallPolicy) (isa left : Bool) :=
  ((reader (prep isa) P left).report (batch isa) rfl rfl).map JobResult.accepted

theorem reports (P : InstallPolicy) (isa left : Bool) :
    results P isa left = List.replicate (if isa then 9 else 10) left := by
  cases isa <;> cases left <;> lem_rfl

-- The inline changes the polymorphic method on HOL4. The direct
-- call still uses the concrete Boolean instance.
theorem values (isa : Bool) :
    (batch isa).claims.map (fun q => (q.key, q.run)) =
      [(["Client", "direct"], true), (["Client", "yes"], isa), (["Client", "no"], false)] := by
  cases isa <;> lem_rfl

def defaultSite (isa : Bool) :=
  ((sites (batch isa).files).attach.find? fun a =>
    a.val.scope.path == ["Client"] && (a.val.decl.val matches .instanceDef ..)).get (by cases isa <;> lem_rfl)

attribute [local irreducible] prep source defaultSite

abbrev site (isa : Bool) := (defaultSite isa).val
theorem hr (isa : Bool) : (site isa).before.rules = some (policy (prep isa)) :=
  (site isa).through.rules_eq.symm.trans (batch isa).files.extension.rules_eq
def readDefault (isa : Bool) :=
  let p := prep isa
  scheduledWith? p (inc p true) (source isa) (site isa) (hooks := hooks p)

def evidence (isa : Bool) :
    Evidence (decls (prep isa) true) (hr isa) (site isa).install.extension
      (site isa).scope (site isa).decl (site isa).pub :=
  (readDefault isa).get (by cases isa <;> lem_rfl)

theorem combined (isa : Bool) : ((evidence isa).language matches .combined ..) = true := by
  cases isa <;> lem_rfl

-- The rejected copy cannot issue a certificate even with more fuel.
theorem wrong (isa : Bool) :
    ¬ Lem.Reconstruction.Whole.Covered (contract (decls (prep isa) false)) (site isa).install.extension
      (site isa).scope (site isa).decl (site isa).pub := by
  intro ok
  let after := (site isa).install.extension.rules_eq.trans (hr isa)
  have zero : ((decls (prep isa) false).readNotes after).length = 0 := by
    cases isa <;> lem_rfl
  exact Nat.succ_ne_zero _ ((requires_note (hr isa) ok).symm.trans zero)

theorem solved (P : InstallPolicy) (isa : Bool) :
    ((reader (prep isa) P true).files? (batch isa).files rfl rfl).isSome := by
  refine ((reader (prep isa) P true).report_all (batch isa) rfl rfl).symm.trans ?_
  have h := congrArg (fun xs : List Bool => xs.all id) (reports P isa true)
  simpa [results, List.all_map] using h

abbrev alignment (P : InstallPolicy) (isa : Bool) :=
  Guarded.alignment (prep isa) (inputLaw P (meanings (prep isa) true))

theorem justified (P : InstallPolicy) (isa : Bool) :
    Justified (alignment P isa) (meanings (prep isa) true) (batch isa) P :=
  Standard.Denotation.Whole.aligned
    (((reader (prep isa) P true).files? (batch isa).files rfl rfl).get (solved P isa)).down (fun _ ok => ok)

theorem ordinary (isa : Bool) : Development.installs (batch isa).files.extension = false :=
  signed_no_batches (inc := decls (prep isa) true) (Q := lang (prep isa) true) (batch isa).files
    (fun a ha => (justified Development.pinned isa a ha).elim fun x _ =>
      (Lem.Reconstruction.Whole.covered_iff _).mpr ⟨x⟩)

open Development.Target Standard.VerifiedTargets
theorem consistent (isa : Bool) (P : InstallPolicy) C
    (M : (Development.Signature.mk (World.start (policy (prep isa)) (prep isa).types) C).Model) :
    let e := (batch isa).files.extension
    ∃! I : Core.Interpretation (Imports e), permitted P e C I ∧ (restore e I).reduct e.hom = M.val :=
  Standard.Denotation.Whole.assignment P _ C (Development.no_install_bijective P _ C (ordinary isa)) M

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
    (E : EquationCompiler c)

-- Observe the recovered method at its original site and all three
-- assertions in the same model of the complete history.
def Result (isa : Bool) : Prop :=
  ∃ X : B.Mod (c.sig (batch isa).world.frag),
    let N : Core.Interpretation (batch isa).world.frag := c.mod _ X
    E.Solves (batch isa).files.extension X ∧
    (evidence isa).Agrees (N.reduct (site isa).suffix.hom) ∧
    ∀ q ∈ (batch isa).claims, (B.I.obj _).Sat X (c.sen _ (Development.assertion q)) ↔ q.run = true

theorem result (expands : c.ModelExpansive) (isa : Bool) : Result E isa := by
  obtain ⟨X, history, eq, all⟩ := runtime_target (inc := decls (prep isa) true)
    E expands (justified Development.pinned isa)
  obtain ⟨_, _, _, ag⟩ := all (site isa) (defaultSite isa).property
  refine ⟨X, history, ag _ (evidence isa), fun q _ => ?_⟩
  exact (((c.ρ.app _).sat X _).trans (iff_of_eq (congrArg (Development.assertion q).holds eq))).trans
    (Development.assertion_iff q _)

theorem hol4Case (V : HOL4.FromLem.Family.Supply) : Result (hol4 V) false :=
  result _ (HOL4.FromLem.Family.lower_modelExpansive V) false

theorem isabelleCase : Result isabelle true :=
  result _ ToIsabelle.modelExpansive true

run_elab do
  for name in [``requires_note, ``installReaderWith, ``scheduledWith?, ``inputReaderWith, ``not_signed, ``signed_no_batches,
      ``runtime_target, ``reports, ``values, ``combined, ``wrong, ``justified, ``consistent,
      ``hol4Case, ``isabelleCase] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.SupplementalTests
