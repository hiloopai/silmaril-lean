module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
public import Silmaril.Logic.Lem.Reconstruction.Whole.Checked
public import Silmaril.Logic.Lem.Datatype.Source.Whole.Standard
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Read
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GuardedTargets
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Lexical
public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Check
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Written.Read

/-! # One source reader for a Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration Expression.Read.Combined
variable {t : Surface.Target} (p : Standard.Prepared t)

namespace Bundle

abbrev Prepared (p : Standard.Prepared t) := Bundle (some p.rules) p.types

def reader (B : Prepared p) (fuel := 256) : ReaderAt (Guarded.alignment p B.law) (some p.rules) p.types :=
  Guarded.reader p B.install fuel

/-- Check the original binding, registered dictionary and actual introduction. -/
def qualifiedValues (fuel := 256) : Prepared p where
  contract := Classes.Reconstruction.Whole.contractWith p.classes (Classes.Reconstruction.Whole.Lexical.profile p)
  law := Classes.Reconstruction.Whole.lawWith p.classes (Classes.Reconstruction.Whole.Lexical.profile p)
  install {_ s d pub} hr hd i :=
    match d.val with
    | .value (.plain ..) | .value (.inline ..) | .value (.transform ..) =>
      (Classes.Reconstruction.Whole.Lexical.read? p hr hd i.extension s d pub fuel).map
        fun ⟨_, body⟩ => ⟨body.installation, body.matches⟩
    | _ => none

/-- No backend literal is assigned implicitly. -/
def fields (assign : Directives.Linker.Field.Whole.Assignment) : Prepared p :=
  ofReader (Directives.Linker.Field.Whole.reader p assign) p.types

/-- Validate a catalogue specification against the actual incoming slot,
including when the Standard basis is part of a larger policy. -/
def catalogue {r} (i : Component p.rules r p.types) : Bundle (some r) p.types :=
  (ofInstall (Library.Numbers.Installation.reader p i)).restrict (· matches .spec ..)

def standard (fuel := 256) : Prepared p :=
  let types := ofReader (Datatype.Source.Whole.reader p) p.types
  let relations := ofReader (Indreln.Source.Coverage.reader p.ownsRelations) p.types
  let recursion := ofReader (Recursion.Source.Written.standardReader p) p.types
  let numeric := ofReader (Numeric.Source.Whole.reader p) p.types
  ((types.union relations).union (numeric.union (catalogue p (.refl _)))).union ((recursion.union (qualifiedValues p fuel)).union
    (fields p Directives.Linker.Field.Whole.unassigned))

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

end Silmaril.Logic.Lem.Reconstruction.Whole
