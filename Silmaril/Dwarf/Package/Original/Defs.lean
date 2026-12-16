module

public import Silmaril.Dwarf.Package.Catalog.Defs

/-! # Compare a packaged unit with a separately supplied original split object -/

@[expose] public section
namespace Silmaril.Dwarf.Package

def Bundle.localUnit (b : Bundle) (r : UnitRow) : Local := ⟨b.src, b.dir, r.key, r.raw⟩

def Local.original (l : Local) (sections : Sections) : Info.Context :=
  { l.info with sections := fun _ => sections }

def Local.strings (l : Local) : List Info.Attribute :=
  (l.raw.entries.flatMap Info.Die.attrs).filter fun a =>
    (Info.formClasses .v5 a.form).contains .string

/-- Require actual byte equality in both mandatory columns. The caller
isolates exactly one original info contribution before comparing. -/
def Local.SameBytes (l : Local) (original : Sections) : Prop :=
  ∀ s ∈ [Wire.Section.info, .abbrev], ∃ bs ∈ (original s).toList, l.sections s = some bs
  deriving Decidable

/-- String offsets may have changed. All strings used by DIEs must still
resolve to identical octets in the two separate string pools. -/
def Local.SameStrings (l : Local) (sections : Sections) : Prop :=
  ∀ a ∈ l.strings, ∃ bs, Info.StringValue l.info l.raw a bs ∧
    Info.StringValue (l.original sections) l.raw a bs

def Local.stringAgrees (l : Local) (sections : Sections) (a : Info.Attribute) : Bool :=
  match l.info.string l.raw a, (l.original sections).string l.raw a with
  | .ok bs, .ok xs => bs == xs
  | _, _ => false

/-- External comparison, separate from internal package validity and ABI agreement. -/
def Bundle.matchesOriginal (b : Bundle) (r : UnitRow) (sections : Sections) : Bool :=
  let l := b.localUnit r
  decide (r ∈ b.rows ∧ l.SameBytes sections) && l.strings.all (l.stringAgrees sections)

end Silmaril.Dwarf.Package
