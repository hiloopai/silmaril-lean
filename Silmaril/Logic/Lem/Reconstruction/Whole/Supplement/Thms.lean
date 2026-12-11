module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Supplement
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Nominal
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

theorem Supplement.PreservesHeaders.allocations {base : Rules} (back : PreservesHeaders base r) :
    PreservesAllocations base r :=
  fun w s d pub v h => back w s d pub v (Supplement.Proofs.alloc_header h)

theorem Supplement.PreservesHeaders.description {base : Rules} (back : PreservesHeaders base r) :
    Standard.Denotation.Whole.PreservesDescription base r :=
  fun w s _ _ _ v _ => back w s _ _ v rfl

theorem Supplement.unfoldr (r : Rules) :
    PreservesAllocations r ((Library.Lists.Unfoldr.rules r.target).union r rfl) :=
  Supplement.Proofs.unfoldr r

theorem Supplement.ordered (p : Standard.Prepared .hol) (arb : Library.Collections.Ordered.Arbitrary) :
    PreservesAllocations p.rules (Library.Collections.Ordered.policy p arb) :=
  Supplement.Proofs.ordered p arb

theorem Supplement.PreservesAllocations.numeric (back : PreservesAllocations p.rules r) {w s d pub} (hr : w.rules = some r)
    (i : CheckedInstallation w s d pub) (h : Numeric.Source.Whole.site d pub) :
    Numeric.Source.Whole.Ready t p.types i.extension s d pub :=
  Supplement.Proofs.numeric p back hr i h

theorem Supplement.PreservesAllocations.datatype (back : PreservesAllocations p.rules r) {w s l ds pub} (hr : w.rules = some r)
    (i : CheckedInstallation w s ⟨l, .types ds⟩ pub) (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    ∃ x : Installation (Datatypes.contract p.groups) i.extension s ⟨l, .types ds⟩ pub, Datatypes.law p.groups x :=
  Supplement.Proofs.datatype p back hr i path

/-- A group with an inductive member cannot be one of the scalar or word
opaque declarations, even on those module paths. -/
theorem Supplement.PreservesAllocations.inductive_group (back : PreservesAllocations p.rules r)
    {w s l ds pub} (hr : w.rules = some r) (i : CheckedInstallation w s ⟨l, .types ds⟩ pub)
    (form : Datatype.Source.Whole.hasInductive (.install s ⟨l, .types ds⟩ pub)) :
    ∃ x : Installation (Datatypes.contract p.groups) i.extension s ⟨l, .types ds⟩ pub, Datatypes.law p.groups x :=
  Supplement.Proofs.inductive_group p back hr i form

theorem Supplement.numeric (back : PreservesHeaders p.rules r) {w s d pub} (hr : w.rules = some r)
    (i : CheckedInstallation w s d pub) (h : Numeric.Source.Whole.site d pub) :
    Numeric.Source.Whole.Ready t p.types i.extension s d pub :=
  Supplement.PreservesAllocations.numeric p back.allocations hr i h

theorem Supplement.datatype (back : PreservesHeaders p.rules r) {w s l ds pub} (hr : w.rules = some r)
    (i : CheckedInstallation w s ⟨l, .types ds⟩ pub) (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    ∃ x : Installation (Datatypes.contract p.groups) i.extension s ⟨l, .types ds⟩ pub, Datatypes.law p.groups x :=
  Supplement.PreservesAllocations.datatype p back.allocations hr i path

namespace Bundle

/-- Prepend local datatype and all-size numeric checks when every
such header still requires the Standard rule on these frames. -/
def withAllocations (B : Bundle (some r) p.types) (back : PreservesAllocations p.rules r) : Bundle (some r) p.types :=
  let types : InstallReaderAt (Datatypes.law p.groups) (some r) p.types := fun {_ s d pub} hr _ i =>
    match d, i with
    | ⟨l, .types ds⟩, i =>
      if path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"] then
        some ⟨back.datatype p hr i path⟩
      else if h : Datatype.Source.Whole.hasInductive (.install s ⟨l, .types ds⟩ pub) then
        some ⟨back.inductive_group p hr i h⟩
      else none
    | _, _ => none
  let numeric : InstallReaderAt (Numeric.Source.Whole.alignment p).install (some r) p.types :=
    fun {_ _ d pub} hr _ i => if h : Numeric.Source.Whole.site d pub then
      some ⟨back.numeric p hr i h⟩ else none
  ((ofInstall types).union (ofInstall numeric)).union B

def withHeaders (B : Bundle (some r) p.types) (back : PreservesHeaders p.rules r) : Bundle (some r) p.types :=
  (B.withAllocations p back.allocations).withDescription p back.description

def headers (inc : Component p.rules r p.types) (back : PreservesHeaders p.rules r)
    (fuel := 256) (hooks : Hooks (some r) p.types := p.adapter r inc) : Bundle (some r) p.types :=
  (component p inc fuel hooks).withHeaders p back

abbrev nominalRules (want : Key → Bool) := (rules p.groups t want).union p.rules rfl
abbrev mappedRules (r : Rules) (level : String → Nat) := (Indreln.Source.Mapped.policy r.target level).union r rfl

def nominalComponent (want : Key → Bool) : Component p.rules (nominalRules p want) p.types :=
  .right (a := rules p.groups t want) (b := p.rules) rfl

def mappedComponent (r : Rules) (level : String → Nat) (D : Core.TypeModel) :
    Component r (mappedRules r level) D :=
  .right (a := Indreln.Source.Mapped.policy r.target level) (b := r) rfl

def mappedNominalComponent (level : String → Nat) (want : Key → Bool) :=
  (nominalComponent p want).trans (mappedComponent (nominalRules p want) level p.types)

open Recursion.Unfold.Written.Local (Selector)

/-- The mapped policy accepts only inductive relations. -/
def mappedSelector (level : String → Nat) : Selector (Indreln.Source.Mapped.policy t level) :=
  fun _ _ _ _ _ _ _ => some ⟨by
    constructor
    · rintro ⟨_, _, _, _, _, _, _, eq, _⟩; cases eq
    · exact fun _ h => h.elim⟩

def nominalSelector (want : Key → Bool) : Selector (nominalRules p want) :=
  Selector.written.union (.global (.standard p)) rfl

/-- For ordinary recursive sites, invert only the issued publication.
The written selector declines every group with nominal scheme keys. -/
def localRecursion (sel : Selector r) (types : Core.TypeModel) : Bundle (some r) types :=
  ofInstall (InstallReader.atTypes (Recursion.Unfold.Written.Local.reader sel) types)

def written {want} (h : Recursion.Nominal.Mutual.Written.Owns p.groups r want) : Bundle (some r) p.types :=
  ofInstall (InstallReader.atTypes (Recursion.Nominal.Mutual.Whole.install? h) p.types)

/-- One selected name requests the complete group. The absence of
saved original RHS evidence cannot be repaired by checking its residual. -/
def nominal (want : Key → Bool := fun _ => true) (fuel := 256)
    (hooks : Hooks (some (nominalRules p want)) p.types := (Recursion.Nominal.Mutual.Written.adapterFor p want).hooks) :
    Bundle (some (nominalRules p want)) p.types :=
  let own : Indreln.Source.Adapter.OwnsRelations (nominalRules p want) :=
    Recursion.Nominal.Mutual.Written.ownsRelations.union p.ownsRelations rfl
  let relations := ofReader (Indreln.Source.Coverage.reader own) p.types
  let body := written p (.adapterFor p want)
  let base := headers p (nominalComponent p want) (Supplement.nominal p.groups want) fuel hooks
  let ownFields := (Directives.Linker.Field.Whole.Owns.written want).union (.standard p) rfl
  let ordinary := localRecursion (nominalSelector p want) p.types
  base.union ((relations.union (body.union ordinary)).union (fieldsWith p ownFields))

/-- Preserve direct and mapped alternatives at the same relation job. -/
def mapped (level : String → Nat) (fuel := 256)
    (hooks : Hooks (some (mappedRules p.rules level)) p.types := p.adapter _ (mappedComponent p.rules level p.types)) :
    Bundle (some (mappedRules p.rules level)) p.types :=
  let base := headers p (mappedComponent p.rules level p.types) (Supplement.mapped level) fuel hooks
  let relations := ofReader (Indreln.Source.Mapped.Coverage.combined p.ownsRelations level) p.types
  let ownFields := (Directives.Linker.Field.Whole.Owns.mapped level).union (.standard p) rfl
  let sel : Selector (mappedRules p.rules level) := (mappedSelector level).union (.global (.standard p)) rfl
  base.union ((relations.union (localRecursion sel p.types)).union (fieldsWith p ownFields))

/-- Mapped policy outside the written nominal policy, in that order. -/
def mappedNominal (level : String → Nat) (want : Key → Bool := fun _ => true) (fuel := 256)
    (hooks : Hooks (some (mappedRules (nominalRules p want) level)) p.types :=
      p.adapter _ (mappedNominalComponent p level want)) :
    Bundle (some (mappedRules (nominalRules p want) level)) p.types :=
  let own : Indreln.Source.Adapter.OwnsRelations (nominalRules p want) :=
    Recursion.Nominal.Mutual.Written.ownsRelations.union p.ownsRelations rfl
  let relations := ofReader (Indreln.Source.Mapped.Coverage.combined own level) p.types
  let body := written p (r := mappedRules (nominalRules p want) level)
    ((Recursion.Nominal.Mutual.Written.Owns.mapped level).union (.adapterFor p want) rfl)
  let inc := mappedNominalComponent p level want
  let back : PreservesHeaders p.rules (mappedRules (nominalRules p want) level) :=
    (Supplement.nominal p.groups want).trans (Supplement.mapped level)
  let ownFields := (Directives.Linker.Field.Whole.Owns.mapped level).union
    ((Directives.Linker.Field.Whole.Owns.written want).union (.standard p) rfl) rfl
  let base := headers p inc back fuel hooks
  let sel : Selector (mappedRules (nominalRules p want) level) := (mappedSelector level).union (nominalSelector p want) rfl
  base.union ((relations.union (body.union (localRecursion sel p.types))).union (fieldsWith p ownFields))

end Bundle
end Silmaril.Logic.Lem.Reconstruction.Whole
