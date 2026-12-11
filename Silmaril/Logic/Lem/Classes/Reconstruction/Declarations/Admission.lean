module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Read
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Declarations.Admission

/-! # Candidate interpretations for whole Lem class installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Elaboration CrossTarget.Scheduled
open Lem.Reconstruction.Whole (Contract Installation Covered InstallReaderAt Plan)
open Development (InstallPolicy)
open Standard.Denotation.Whole (Meaning inputLaw qualifiedMeaning wrappers description)

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel} {inc : Component (Adapter.rules t) r D}
  {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}
  {Q : Classes.Reconstruction.Whole.Profile r D} {k : Plan d}

/-- Checking the interpretation on every permitted input is equivalent
to matching these trees. Even a policy that rejects every primitive
batch admits an extension of the designated preceding model here. -/
theorem input_iff (P : InstallPolicy) (i : Installation (contract inc) f s d pub) :
    inputLaw P (interpretation inc) i ↔ law inc i :=
  Proofs.input_iff P i

theorem declaration_kind (h : contract inc f s d pub k) :
    (d.val matches .classDef .. | .instanceDef ..) = true :=
  Proofs.declaration_kind h

/-- Includes lexical profiles with structured parameters. -/
theorem not_qualified (h : contract inc f s d pub k) :
    ¬ Classes.Reconstruction.Whole.contractWith inc Q f s d pub k :=
  Proofs.not_qualified h

/-- Discharge the overlap condition of Standard's `unionReader`
with the entire specification and qualified-value reader. -/
theorem not_values {g : Datatype.Adapter.Prepared} (h : contract inc f s d pub k) :
    ¬ Contract.union (wrappers.union (description g)) (Classes.Reconstruction.Whole.contract inc) f s d pub k :=
  Proofs.not_values h

/-- The certificate also suffices at arbitrary primitive policies. -/
def inputReader (p : Standard.Prepared t) (P : InstallPolicy) (fuel := 512) :
    InstallReaderAt (inputLaw P (interpretation p.classes)) (some p.rules) p.types :=
  fun hr hd i => (installReader p fuel hr hd i).map fun ⟨ex⟩ =>
    ⟨ex.elim fun a h => ⟨a, (input_iff P a).mpr h⟩⟩

abbrev classContract (inc : Component (Adapter.rules t) r D) : Contract :=
  Contract.union (contract inc) (Classes.Reconstruction.Whole.contract inc)

abbrev classLaw (inc : Component (Adapter.rules t) r D) : Contract.Law (classContract inc) :=
  Contract.Law.union (law inc) (Classes.Reconstruction.Whole.law inc)

abbrev classMeaning (inc : Component (Adapter.rules t) r D) : Meaning (classContract inc) :=
  Meaning.union (interpretation inc) (qualifiedMeaning inc)

/-- Exactly the ordinary syntactic union suffices for both meanings
at all permitted inputs. In particular the reader need not select
different operands for different policies. -/
theorem class_input_iff (P : InstallPolicy) (i : Installation (classContract inc) f s d pub) :
    inputLaw P (classMeaning inc) i ↔ classLaw inc i :=
  Proofs.combined P i (Standard.Denotation.Whole.qualified_iff P)

/-- The same criterion for a client-supplied qualified operand
language. Its equations require realization of that language. -/
theorem class_inputWith_iff (P : InstallPolicy)
    (i : Installation (Contract.union (contract inc) (Classes.Reconstruction.Whole.contractWith inc Q)) f s d pub) :
    inputLaw P (Meaning.union (interpretation inc) (Standard.Denotation.Whole.qualifiedMeaningWith inc Q)) i ↔
      Contract.Law.union (law inc) (Classes.Reconstruction.Whole.lawWith inc Q) i :=
  Proofs.combined P i (Standard.Denotation.Whole.qualifiedWith_iff P)

/-- Read declarations and qualified values once, before choosing a policy. -/
def classReader (p : Standard.Prepared t) (fuel := 512) :
    InstallReaderAt (classLaw p.classes) (some p.rules) p.types :=
  InstallReaderAt.union (installReader p fuel) (Classes.Reconstruction.Whole.install p.classes fuel)

/-- A whole batch with these installations, ordinary definitions and
claims introduces no new primitives, even with a different profile
for the qualified operands. Use `Development.no_install_bijective`
for any starting contract. -/
theorem no_batches {reg fs out target} (b : Files target reg w fs out v)
    (h : ∀ a ∈ sites b, Covered (Contract.union (contract inc) (Classes.Reconstruction.Whole.contractWith inc Q))
      a.install.extension a.scope a.decl a.pub) : Development.installs b.extension = false :=
  Proofs.no_batches b h

open Lem.Reconstruction.Expression.Read.Combined
open Standard.Denotation.Whole (Justified aligned)

/-- Whole-file matching gives both hypotheses on the link needed by
`Justified.joint`, for every policy and initial contract. -/
theorem class_batch (p : Standard.Prepared t) {reg fs} (b : Build p.rules.target reg w fs)
    (P : InstallPolicy) (C : Development.Contract w.frag)
    (h : Lem.Reconstruction.Whole.ChainReady (Guarded.alignment p (classLaw p.classes))
      (Lem.Reconstruction.eraseFiles b.files)) :
    Justified (Guarded.alignment p (classLaw p.classes)) (classMeaning p.classes) b P ∧
      Function.Bijective (Development.inclusion P b.files.extension C).reduct :=
  let ok := aligned h (fun i => (class_input_iff P i).mpr)
  let pure := no_batches (inc := p.classes) (Q := Classes.Reconstruction.Whole.classes p.classes) b.files
    (fun a ha => (ok a ha).elim fun x _ => (Lem.Reconstruction.Whole.covered_iff _).mpr ⟨x⟩)
  ⟨ok, Development.no_install_bijective P _ C pure⟩

open Development.Target
universe u₁ u₂
variable {B : Silmaril.Inst.Institution.{u₁, u₂, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}

/-- One target model solves the equations and realizes every matched
installation. At the designated inputs the source agreement of every
retained selector and instance method is unconditional. -/
theorem class_target (p : Standard.Prepared t) {reg fs} (b : Build p.rules.target reg w fs)
    (E : EquationCompiler c) (expands : c.ModelExpansive)
    (h : Lem.Reconstruction.Whole.ChainReady (Guarded.alignment p (classLaw p.classes))
      (Lem.Reconstruction.eraseFiles b.files)) :
    ∃ X : B.Mod (c.sig b.world.frag),
      let N : Interpretation b.world.frag := c.mod _ X
      E.Solves b.files.extension X ∧ N = Development.runtime b.world ∧
      ∀ a ∈ sites b.files,
        ∃ x : Installation (classContract p.classes) a.install.extension a.scope a.decl a.pub,
          classLaw p.classes x ∧ classMeaning p.classes x (N.reduct a.suffix.hom) ∧
          ∀ on (g : Evidence p.classes on a.install.extension a.scope a.decl a.pub),
            g.Agrees (N.reduct a.suffix.hom) :=
  let both := class_batch p b Development.pinned (Development.fixed w) h
  Proofs.runtime_target E expands both.1 both.2

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
