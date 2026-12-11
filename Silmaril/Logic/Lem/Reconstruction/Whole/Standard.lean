module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
public import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Whole.Standard
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Read
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GuardedTargets
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Install
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Check
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Read

/-! # One source reader for a Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration Expression.Read.Combined
variable {t : Surface.Target} (p : Standard.Prepared t)

namespace Bundle

abbrev Prepared (p : Standard.Prepared t) := Bundle (some p.rules) p.types

def reader (B : Prepared p) (fuel := 256) : ReaderAt (Guarded.alignment p B.law) (some p.rules) p.types :=
  Guarded.reader p B.install fuel

def qualifiedValues (fuel := 256) : Prepared p :=
  (ofInstall (Classes.Reconstruction.Whole.Lexical.install p fuel)).restrict
    (· matches .value (.plain ..) | .value (.inline ..) | .value (.transform ..))

def classes (fuel := 512) : Prepared p :=
  (ofInstall (Classes.Reconstruction.Declarations.installReader p fuel)).restrict
    (· matches .classDef .. | .instanceDef ..)

/-- No backend literal is assigned implicitly. -/
def fields (assign : Directives.Linker.Field.Whole.Assignment) : Prepared p :=
  ofReader (Directives.Linker.Field.Whole.reader p assign) p.types

/-- Validate a catalogue specification against the actual incoming slot,
including when the Standard basis is part of a larger policy. -/
def catalogue {r} (i : Component p.rules r p.types) : Bundle (some r) p.types :=
  (ofInstall (Library.Numbers.Installation.reader p i)).restrict (· matches .spec ..)

open Recursion.Source.Written.Curried in
def recursion : Prepared p :=
  ⟨all t, Matches t, fun hr _ i => Recursion.Source.Written.Curried.standardReader p hr i⟩

def standard (fuel := 256) : Prepared p :=
  let types := ofReader (Datatype.Source.Whole.reader p) p.types
  let relations := ofReader (Indreln.Source.Coverage.reader p.ownsRelations) p.types
  let numeric := ofReader (Numeric.Source.Whole.reader p) p.types
  let declarations := (types.union relations).union (numeric.union (catalogue p (.refl _)))
  let values := (recursion p).union (qualifiedValues p fuel)
  let other := (classes p).union (fields p Directives.Linker.Field.Whole.unassigned)
  declarations.union (values.union other)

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

end Silmaril.Logic.Lem.Reconstruction.Whole
