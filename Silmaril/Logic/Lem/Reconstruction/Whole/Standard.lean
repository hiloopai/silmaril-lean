module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
public import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Whole.Standard
public import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
public import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Read
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Read
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Thms
public import Silmaril.Logic.Lem.Library.Word.Installation.Thms
public import Silmaril.Logic.Lem.Library.Word.Installation.Unavailable
public import Silmaril.Logic.Lem.Library.Boolean.Installation.Thms
public import Silmaril.Logic.Lem.Library.Basic.Installation.Thms
public import Silmaril.Logic.Lem.Library.Lists.Installation.Thms
public import Silmaril.Logic.Lem.Library.Collections.Installation.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Read
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GuardedTargets
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Specification
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Check
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Read
public import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Read
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Read
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Read

/-! # One source reader for a Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration Expression.Read.Combined
variable {t : Surface.Target} (p : Standard.Prepared t)

namespace Bundle

abbrev Prepared (p : Standard.Prepared t) := Bundle (some p.rules) p.types

/-- A component supplies the imports for interpreting expressions.
Installation contracts must already be justified at the larger policy. -/
def readerWith {r} (inc : Component p.rules r p.types) (B : Bundle (some r) p.types) (fuel := 256)
    (hooks : Hooks (some r) p.types := p.adapter r inc) :
    ReaderAt (Guarded.alignment p B.law) (some r) p.types :=
  Guarded.readerWith p inc B.install fuel hooks

/-- Wrapper equations use the incoming operation. Description requires
an independent policy on the fresh primitive at the prepared carriers. -/
def specifications {I} (ref : Standard.Denotation.Whole.ReferenceAt I Library.Structural.Description.key) :
    Prepared p :=
  (ofInstall (Standard.Denotation.Whole.specificationReader p ref)).restrict (· matches .spec ..)

/-- Add only the description check. An extension may authorize other
specifications without consulting Standard. -/
def withDescription {r} (B : Bundle (some r) p.types)
    (back : Standard.Denotation.Whole.PreservesDescription p.rules r) : Bundle (some r) p.types :=
  B.union (ofInstall (Standard.Denotation.Whole.descriptionReaderWith p back
    (Standard.Denotation.Whole.fresh_at _)))

def pending {r} (inc : Component (Classes.Adapter.rules t) r p.types) : Bundle (some r) p.types :=
  (ofInstall (Classes.Reconstruction.Whole.Specification.install inc)).restrict (· matches .spec ..)

def reader (B : Prepared p) (fuel := 256) : ReaderAt (Guarded.alignment p B.law) (some p.rules) p.types :=
  Guarded.reader p B.install fuel

/-- Compare the original Boolean operand with the actual definition.
No inversion of the enclosing policy is needed. -/
def booleans {r : Rules} {D : Core.TypeModel} : Bundle (some r) D :=
  (ofInstall Library.Boolean.Installation.reader).restrict (· matches .value (.plain ..) | .value (.inline ..))

def qualifiedValues (fuel := 256) : Prepared p :=
  (ofInstall (Classes.Reconstruction.Whole.Lexical.install p fuel)).restrict
    (· matches .value (.plain ..) | .value (.inline ..) | .value (.transform ..))

/-- Use the component's full expression vocabulary for class operands.
Retain the smaller class reader as a fallback. -/
def qualifiedWith {r} (inc : Component p.rules r p.types) (fuel := 256)
    (hooks : Hooks (some r) p.types := p.adapter r inc) : Bundle (some r) p.types :=
  let full := ofInstall (Classes.Reconstruction.Whole.Under.install p inc fuel hooks)
  let basic := ofInstall (Classes.Reconstruction.Whole.install (p.classes.trans inc) fuel)
  (full.union basic).restrict (· matches .value (.plain ..) | .value (.inline ..) | .value (.transform ..))

def patterns (fuel := 256) : Prepared p :=
  ofInstall (Pattern.Source.Whole.standard p (Guarded.expressions p fuel) fuel)

def classesWith {r} (inc : Component p.rules r p.types) (fuel := 512)
    (hooks : Hooks (some r) p.types := p.adapter r inc) : Bundle (some r) p.types :=
  (ofInstall (Classes.Reconstruction.Declarations.installReaderWith p inc fuel hooks)).restrict
    (· matches .classDef .. | .instanceDef ..)

def classes (fuel := 512) : Prepared p :=
  classesWith p (.refl _) fuel p.hooks

/-- Require inversion on the same field premises even in a larger
policy. A backend assignment is always explicit. -/
def fieldsWith {r} (own : Directives.Linker.Field.Whole.Owns p.groups r)
    (assign := Directives.Linker.Field.Whole.unassigned) : Bundle (some r) p.types :=
  ofReader (Directives.Linker.Field.Whole.readerWith own assign) p.types

/-- No backend literal is assigned implicitly. -/
def fields (assign : Directives.Linker.Field.Whole.Assignment) : Prepared p :=
  fieldsWith p (.standard p) assign

/-- Validate a catalogue specification against the actual incoming slot,
including when the Standard basis is part of a larger policy. -/
def catalogue {r} (i : Component p.rules r p.types) : Bundle (some r) p.types :=
  (ofInstall (Library.Numbers.Installation.reader p i)).restrict (· matches .spec ..)

/-- A separate format policy can supply its own component. Use only
the prepared carriers for the selected target. -/
def directiveConfig {r} (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types) :
    Directives.Linker.Whole.Config t r p.types where
  selected := inc.rules.1.symm
  classes := some (p.classes.trans inc)
  hooks := hooks
  carriers := ⟨_, if t == .hol then p.abstracts else []⟩

/-- Try the verified quotation vocabulary first, then the supplied
expression reader for richer Lem operands. Neither interprets arbitrary
backend text. The incoming frame and publication are rechecked. -/
def directives {r D P} {A : Alignment P} (c : Directives.Linker.Whole.Config t r D)
    (R : ReaderAt A (some r) D) : Bundle (some r) D :=
  let builtin := ofInstall (Directives.Linker.Whole.builtin c).install
  let extra := ofInstall (Directives.Linker.Whole.reader A c R.expression).install
  -- Both readers check the same offer. With no children a different
  -- expression reader has nothing left to discharge.
  (builtin.union (extra.restrict (fun d => !(operands d).isEmpty))).restrict
    (· matches .directive .. | .spec .. | .value (.plain ..) | .value (.inline ..) | .value (.transform ..))

/-- Check pattern registration, word type printers and administrative
steps. A termination request leaves the equations unchanged. -/
def librarySites {r} (inc : Component p.rules r p.types) : Bundle (some r) p.types :=
  let patterns := (ofInstall (Pattern.Source.Whole.Families.reader p inc)).restrict (· matches .directive (.patternMatch ..))
  let headers := ofInstall (Directives.Linker.Whole.LibrarySites.reader _ t inc.rules.1.symm p.machine)
  (patterns.union headers).restrict (· matches .directive ..)

/-- The protected Num and word headers have their own transition and
carrier checks. Word definitions also check the imported slot and Size note. -/
def protectedHeaders {r} (inc : Component p.rules r p.types) : Bundle (some r) p.types :=
  let num := ofInstall (Standard.Denotation.Whole.NumTypes.reader p (r := r))
  let word := ofInstall (Library.Word.Installation.reader p inc)
  let reserved := ofInstall (Library.Word.Installation.Unavailable.reader p inc)
  (num.union (word.union reserved)).restrict (· matches .types .. | .spec ..)

/-- Try the existing interpreted templates before recovering an
external printer with typed interpretation requests. -/
def presentations {r P} {A : Alignment P} (inc : Component p.rules r p.types)
    (hooks : Hooks (some r) p.types) (R : ReaderAt A (some r) p.types) (fuel := 256) :
    Bundle (some r) p.types :=
  let templates := directives (directiveConfig p inc hooks) R
  let foreign := (ofInstall (Directives.Linker.Whole.Printers.reader p inc hooks fuel)).restrict
    (· matches .backendModules .. | .directive (.typeRep ..) | .directive (.termRep _ .function ..) | .value (.inline ..))
  ((librarySites p inc).union templates).union foreign

/-- Structural equality uses the incoming basis. A type-only comparison
creates no callable symbol. -/
def comparisons {r} (inc : Component p.rules r p.types) : Bundle (some r) p.types :=
  let eq := ofInstall (Library.Basic.Installation.reader p inc Development.freshReference)
  let pair := ofInstall (Library.Basic.Installation.Pair.reader (r := r) (D := p.types))
  (eq.union pair).restrict (· matches .spec ..)

/-- Headers with a pending class implementation, a type-only inactive
sibling, or a saved definition have separate contracts. -/
def signatures {r} (inc : Component p.rules r p.types) : Bundle (some r) p.types :=
  let inactive := ofInstall (Unavailable.Inactive.Whole.install (r := r) (D := p.types))
  let missing := ofInstall (Standard.Denotation.Whole.NumExtra.reader (r := r) (D := p.types))
  let headers := (pending p (p.classes.trans inc)).union (inactive.union missing)
  let definitions := (ofInstall Library.Lists.Installation.reader).union (catalogue p inc)
  let collections := Library.Collections.Installation.standard p inc
  ((headers.union definitions).union (collections.union (comparisons p inc))).restrict (· matches .spec ..)

open Recursion.Source.Written.Curried in
def recursion : Prepared p :=
  ⟨all t, Matches t, fun hr _ i => Recursion.Source.Written.Curried.standardReader p hr i⟩

/-- Check the actual installation instead of inverting an arbitrary
union. These cases need only forward inclusion and the supplied
expression proposals. A shadowed declaration may still decline. -/
def component {r} (inc : Component p.rules r p.types) (fuel := 256)
    (hooks : Hooks (some r) p.types := p.adapter r inc) : Bundle (some r) p.types :=
  let R := Guarded.expressionsWith p inc fuel hooks
  let pattern := ofInstall (Pattern.Source.Whole.reader p inc hooks R fuel)
  let wrappers := ofInstall (Standard.Denotation.Whole.wrapperReaderWith p inc Development.freshReference)
  let specs := (signatures p inc).union (wrappers.restrict (· matches .spec ..))
  let values := (booleans.union (qualifiedWith p inc fuel hooks)).union pattern
  let decls := (specs.union (protectedHeaders p inc)).union (classesWith p inc (hooks := hooks))
  (decls.union values).union (presentations p inc hooks R fuel)

def standard (fuel := 256) : Prepared p :=
  let types := ofReader (Datatype.Source.Whole.reader p) p.types
  let relations := ofReader (Indreln.Source.Coverage.reader p.ownsRelations) p.types
  let numeric := ofReader (Numeric.Source.Whole.reader p) p.types
  let specs := (signatures p (.refl _)).union (specifications p (Standard.Denotation.Whole.fresh_at _))
  let declarations := (types.union relations).union (numeric.union (specs.union (protectedHeaders p (.refl _))))
  let values := ((recursion p).union booleans).union ((qualifiedValues p fuel).union (patterns p fuel))
  let other := (classes p).union (fields p Directives.Linker.Field.Whole.unassigned)
  let printers := presentations p (.refl _) p.hooks (Guarded.expressions p fuel) fuel
  (declarations.union values).union (other.union printers)

end Bundle

def standardReader (fuel := 256) := Bundle.reader p (Bundle.standard p fuel) fuel

def Bundle.readDevelopment? (B : Bundle.Prepared p) {fs} (b : DevelopmentWith p.rules p.types fs) (fuel := 256) :
    Option (Certificate (B.reader p fuel) b) :=
  (B.reader p fuel).readBuild? b rfl rfl

/-- Accept only if every job of this link is covered. Use
`Certificate.tree` and `Certificate.matches` for the whole source judgment. -/
def readLinked? {ss} (d : Standard.Linked t ss) (fuel := 256) :
    Option (Certificate (standardReader d.prepared fuel) d.development) :=
  (Bundle.standard d.prepared fuel).readDevelopment? d.prepared d.development fuel

def reportLinked {ss} (d : Standard.Linked t ss) (fuel := 256) : List JobResult :=
  (standardReader d.prepared fuel).report d.development rfl rfl

theorem reportLinked_all {ss} (d : Standard.Linked t ss) (fuel := 256) :
    (reportLinked d fuel).all JobResult.accepted = (readLinked? d fuel).isSome :=
  ((standardReader d.prepared fuel).report_all _ rfl rfl).trans
    ((standardReader d.prepared fuel).readBuild_isSome _ rfl rfl).symm

variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : Core.TypeModel} {R : ReaderAt A r D}
    {reg w fs} {b : Build t reg w fs}

open Standard.Denotation.Whole in
/-- Verification on restored primitive inputs suffices in all lexical
reducts, including for non-pinned initial interpretations. -/
theorem Certificate.justified (u : Certificate R b) {I : Development.InstallPolicy} {M : Meaning P.install}
    (checks : ∀ {w v} {f : Extension w v} {s d pub} (x : Installation P.install f s d pub),
      A.install x → inputLaw I M x) : Justified A M b I :=
  aligned ((build_ready_iff b).mpr ⟨u.tree, u.matches⟩) checks

end Silmaril.Logic.Lem.Reconstruction.Whole
