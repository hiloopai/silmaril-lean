module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Proofs.Dwarf.Info.Payload.Fields
import Silmaril.Proofs.Dwarf.Info.Payload.Entries
import Silmaril.Proofs.Dwarf.Info.Payload.Units
import Silmaril.Proofs.Dwarf.Info.Payload.Header
import Silmaril.Proofs.Dwarf.Info.Payload.Selectors
import Silmaril.Proofs.Dwarf.Info.Payload.Abbreviation
import Silmaril.Proofs.Dwarf.Info.Payload.Unique

/-! # Exact form payload and consumption contracts -/

public section
namespace Silmaril.Dwarf.Info.Payload

open Wire (Cursor Endian)

variable {e : Endian} {h : Header} {c rest : Cursor} {v : Value}

/-- Necessary and sufficient byte conditions for the selected layout. -/
theorem payload_iff {l : Layout} :
    Read.payload e l c = .ok (v, rest) ↔ Encodes e l c v rest :=
  Proofs.Dwarf.Info.Payload.payload_iff

/-- Lower-level value reader. Version checking belongs to the attribute reader. -/
theorem value_iff {form : Nat} {ic : Option Int} :
    Read.value e h form ic c = .ok (v, rest) ↔
      ∃ l, layout h form ic = some l ∧ Encodes e l c v rest :=
  Proofs.Dwarf.Info.Payload.value_iff

/-- The remaining-byte fuel does not exclude any complete selector chain. -/
theorem actualForm_iff {declared actual : Nat} :
    Read.actualForm declared c = .ok (actual, rest) ↔ Selectors declared c actual rest :=
  Proofs.Dwarf.Info.Payload.actualForm_iff

theorem readAttribute_iff {s : Spec} {a : Attribute} :
    Read.readAttribute e h s c = .ok (a, rest) ↔ AttributeBytes e h s c a rest :=
  Proofs.Dwarf.Info.Payload.readAttribute_iff

/-- Direct constants consume no DIE bytes, even at the end of a unit. -/
theorem directImplicit (v5 : h.version = .v5) (name : Nat) (n : Int) :
    Read.readAttribute e h ⟨name, 0x21, some n⟩ c = .ok (⟨name, 0x21, .signed n⟩, c) :=
  Proofs.Dwarf.Info.Payload.directImplicit v5 name n c

/-- Repeated selectors must end in 0x21 followed by an actual SLEB128 field. -/
theorem indirectImplicit_iff (v5 : h.version = .v5) (name : Nat) (n : Int) :
    Read.readAttribute e h ⟨name, 0x16, none⟩ c = .ok (⟨name, 0x21, .signed n⟩, rest) ↔
      ∃ mid, Selectors 0x16 c 0x21 mid ∧ Signed mid n rest :=
  Proofs.Dwarf.Info.Payload.indirectImplicit_iff v5 name n

/-- The ordered list includes evidence of its paired zero terminator. -/
theorem specs_sound {p : Profile} {ver : Version} {ss : List Spec}
    (ok : Read.specs p ver c = .ok (ss, rest)) : Declarations SpecBytes c ss rest :=
  Proofs.Dwarf.Info.Payload.specs_sound ok

/-- Every declaration, nested specification and terminator belongs to the
same bounded abbreviation section. -/
theorem abbreviations_sound {p : Profile} {ver : Version} {xs : List Abbreviation}
    (ok : Read.abbreviations p ver c = .ok (xs, rest)) :
    Declarations AbbreviationBytes c xs rest :=
  Proofs.Dwarf.Info.Payload.abbreviations_sound ok

/-- Each payload begins exactly where the preceding one ends. -/
theorem attributes_iff {ss : List Spec} {attrs : List Attribute} :
    ss.mapM (Read.readAttribute e h) c = .ok (attrs, rest) ↔
      Attributes e h ss c attrs rest :=
  Proofs.Dwarf.Info.Payload.attributes_iff

theorem event_sound {table : List Abbreviation} {parent : Option Nat} {ev : Event}
    (ok : Read.event e h table parent c = .ok (ev, rest)) : EventBytes e h table c ev rest :=
  Proofs.Dwarf.Info.Payload.event_sound ok

/-- Every decoded DIE is backed by its exact payloads in the original
section and by a terminated table at the declared abbreviation offset. -/
theorem decode_payloads {p : Profile} {sections : Sections} {obj : Nat} {s : Space}
    {us : List DebugUnit} (ok : decode p e sections obj s = .ok us) :
    ∃ data, sections s.sectionId = some data ∧ ∀ u ∈ us, UnitBytes sections e data u :=
  Proofs.Dwarf.Info.Payload.decode_payloads ok

/-- In addition to the exact bytes, ordinary specifications exclude both zeros. -/
theorem table_sound {p : Profile} {ver : Version} {xs : List Abbreviation}
    (ok : Read.abbreviations p ver c = .ok (xs, rest)) : TableBytes c xs rest :=
  Proofs.Dwarf.Info.Payload.table_sound ok

theorem decode_tables {p : Profile} {sections : Sections} {obj : Nat} {s : Space}
    {us : List DebugUnit} (ok : decode p e sections obj s = .ok us) :
    ∃ data, sections s.sectionId = some data ∧ ∀ u ∈ us, UnitTableBytes sections e data u :=
  Proofs.Dwarf.Info.Payload.decode_tables ok

/-- Independent of profile and version, the bytes determine both the
declarations and the cursor immediately after the table terminator. -/
theorem table_unique {other : Cursor} {xs ys : List Abbreviation}
    (a : TableBytes c xs rest) (b : TableBytes c ys other) : xs = ys ∧ rest = other :=
  Proofs.Dwarf.Info.Payload.table_unique a b

theorem table_progress {xs : List Abbreviation} (a : TableBytes c xs rest) :
    rest.data = c.data ∧ rest.limit = c.limit ∧ c.pos < rest.pos :=
  Proofs.Dwarf.Info.Payload.table_progress a

theorem codes_distinct {p : Profile} {ver : Version} {xs : List Abbreviation}
    (ok : Read.abbreviations p ver c = .ok (xs, rest)) : (xs.map Abbreviation.code).Nodup :=
  Proofs.Dwarf.Info.Payload.codes_distinct ok

/-- The opaque-name reader has exactly the same byte and code-uniqueness
obligations as the strict reader. -/
theorem table_with {vendor : Bool} {p : Profile} {ver : Version} {xs : List Abbreviation}
    (ok : Read.abbreviationsWith vendor p ver c = .ok (xs, rest)) :
    TableBytes c xs rest ∧ (xs.map Abbreviation.code).Nodup :=
  ⟨Proofs.Dwarf.Info.Payload.table_with ok, Proofs.Dwarf.Info.Payload.codes_with ok⟩

theorem decode_origins {p : Profile} {sections : Sections} {obj : Nat} {s : Space}
    {us : List DebugUnit} (ok : decode p e sections obj s = .ok us) :
    ∃ data, sections s.sectionId = some data ∧
      ∀ u ∈ us, UnitTableBytes sections e data u ∧ HeaderOrigin e data u :=
  Proofs.Dwarf.Info.Payload.decode_origins ok

/-- Reread one entry from its independent payload witness with any parent.
Changing the supplied parent has no effect on byte consumption. -/
theorem event_read {table : List Abbreviation} {parent : Option Nat} {ev : Event}
    (nd : (table.map Abbreviation.code).Nodup) (bytes : EventBytes e h table c ev rest) :
    Read.event e h table parent c = .ok (ev.withParent parent, rest) :=
  Proofs.Dwarf.Info.Payload.event_read nd bytes

theorem event_source {table : List Abbreviation} {ev : Event} (b : EventBytes e h table c ev rest) :
    rest.data = c.data ∧ rest.limit = c.limit :=
  Proofs.Dwarf.Info.Payload.event_source b

theorem header_id {fmt : Wire.Format} {id : UnitId}
    (ok : Read.header e fmt id c = .ok (h, rest)) : h.id = id :=
  (Proofs.Dwarf.Info.Payload.header_cursor ok).2.2.2

end Silmaril.Dwarf.Info.Payload
