module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Supplement

/-! # Reusing checks at the extended policy of a Lem link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration Supplement
open Recursion.Nominal.Mutual.Written (rules)
variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}

theorem Supplement.nominal (g : Datatype.Adapter.Prepared) (want : Key → Bool) :
    PreservesHeaders r ((rules g r.target want).union r rfl) :=
  Supplement.Proofs.nominal g want

theorem Supplement.mapped (level : String → Nat) :
    PreservesHeaders r ((Indreln.Source.Mapped.policy r.target level).union r rfl) :=
  Supplement.Proofs.mapped level

theorem Supplement.numeric (back : PreservesHeaders p.rules r) {w s d pub} (hr : w.rules = some r)
    (i : CheckedInstallation w s d pub) (h : Numeric.Source.Whole.site d pub) :
    Numeric.Source.Whole.Ready t p.types i.extension s d pub :=
  Supplement.Proofs.numeric p back hr i h

theorem Supplement.datatype (back : PreservesHeaders p.rules r) {w s l ds pub} (hr : w.rules = some r)
    (i : CheckedInstallation w s ⟨l, .types ds⟩ pub) (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    ∃ x : Installation (Datatypes.contract p.groups) i.extension s ⟨l, .types ds⟩ pub, Datatypes.law p.groups x :=
  Supplement.Proofs.datatype p back hr i path

namespace Bundle

/-- Local type groups, all-size numeric definitions and catalogue
specifications. Only the catalogue uses the forward inclusion. -/
def headers (inc : Component p.rules r p.types) (back : PreservesHeaders p.rules r) : Bundle (some r) p.types :=
  let types : InstallReaderAt (Datatypes.law p.groups) (some r) p.types := fun {_ s d _} hr _ i =>
    match d, i with
    | ⟨_, .types _⟩, i =>
      if path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"] then
        some ⟨Supplement.datatype p back hr i path⟩
      else none
    | _, _ => none
  let numeric : InstallReaderAt (Numeric.Source.Whole.alignment p).install (some r) p.types :=
    fun {_ _ d pub} hr _ i => if h : Numeric.Source.Whole.site d pub then
      some ⟨Supplement.numeric p back hr i h⟩ else none
  ((ofInstall types).union (ofInstall numeric)).union (catalogue p inc)

abbrev nominalRules (want : Key → Bool) := (rules p.groups t want).union p.rules rfl
abbrev mappedRules (r : Rules) (level : String → Nat) := (Indreln.Source.Mapped.policy r.target level).union r rfl

def nominalComponent (want : Key → Bool) : Component p.rules (nominalRules p want) p.types :=
  .right (a := rules p.groups t want) (b := p.rules) rfl

def mappedComponent (r : Rules) (level : String → Nat) (D : Core.TypeModel) :
    Component r (mappedRules r level) D :=
  .right (a := Indreln.Source.Mapped.policy r.target level) (b := r) rfl

def written {want} (h : Recursion.Nominal.Mutual.Written.Owns p.groups r want) : Bundle (some r) p.types :=
  ofInstall (InstallReader.atTypes (Recursion.Nominal.Mutual.Whole.install? h) p.types)

/-- One selected name requests the complete group. The absence of
saved original RHS evidence cannot be repaired by checking its residual. -/
def nominal (want : Key → Bool := fun _ => true) : Bundle (some (nominalRules p want)) p.types :=
  let own : Indreln.Source.Adapter.OwnsRelations (nominalRules p want) :=
    Recursion.Nominal.Mutual.Written.ownsRelations.union p.ownsRelations rfl
  let relations := ofReader (Indreln.Source.Coverage.reader own) p.types
  let body := written p (.adapterFor p want)
  let base := headers p (nominalComponent p want) (Supplement.nominal p.groups want)
  base.union (relations.union body)

/-- Preserve direct and mapped alternatives at the same relation job. -/
def mapped (level : String → Nat) : Bundle (some (mappedRules p.rules level)) p.types :=
  let base := headers p (mappedComponent p.rules level p.types) (Supplement.mapped level)
  base.union (ofReader (Indreln.Source.Mapped.Coverage.combined p.ownsRelations level) p.types)

/-- Mapped policy outside the written nominal policy, in that order. -/
def mappedNominal (level : String → Nat) (want : Key → Bool := fun _ => true) :
    Bundle (some (mappedRules (nominalRules p want) level)) p.types :=
  let own : Indreln.Source.Adapter.OwnsRelations (nominalRules p want) :=
    Recursion.Nominal.Mutual.Written.ownsRelations.union p.ownsRelations rfl
  let relations := ofReader (Indreln.Source.Mapped.Coverage.combined own level) p.types
  let body := written p (r := mappedRules (nominalRules p want) level)
    ((Recursion.Nominal.Mutual.Written.Owns.mapped level).union (.adapterFor p want) rfl)
  let inc := (nominalComponent p want).trans (mappedComponent (nominalRules p want) level p.types)
  let back : PreservesHeaders p.rules (mappedRules (nominalRules p want) level) :=
    (Supplement.nominal p.groups want).trans (Supplement.mapped level)
  (headers p inc back).union (relations.union body)

end Bundle
end Silmaril.Logic.Lem.Reconstruction.Whole
