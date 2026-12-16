module

public import Silmaril.Dwarf.Info.Traversal.Defs
import Silmaril.Proofs.Dwarf.Info.Traversal.Scan
import Silmaril.Proofs.Dwarf.Info.Traversal.Section
import Silmaril.Proofs.Dwarf.Info.Traversal.Layout
import Silmaril.Proofs.Dwarf.Info.Traversal.Header
import Silmaril.Proofs.Dwarf.Info.Traversal.Unique

/-! # Whole-section boundary contracts -/

public section
namespace Silmaril.Dwarf.Info.Traversal

variable {p : Profile} {data : ByteArray} {ts : List Table}
variable {e : Wire.Endian} {sections : Sections} {obj : Nat} {space : Space} {idx : Index}

/-- Includes unused tables and both levels of terminator. -/
theorem scan_sound (ok : scan p data = .ok ts) : Run (.ofBytes data) ts :=
  Proofs.Dwarf.Info.Traversal.scan_sound ok

/-- Allowing opaque user attribute names preserves whole-table framing. -/
theorem scan_with {vendor : Bool} (ok : scanWith vendor p data = .ok ts) :
    Run (.ofBytes data) ts :=
  Proofs.Dwarf.Info.Traversal.scan_with ok

theorem table_codes (a : Run (.ofBytes data) ts) {t : Table} (mem : t ∈ ts) :
    (t.declarations.map Abbreviation.code).Nodup :=
  (Proofs.Dwarf.Info.Traversal.source a mem).1

theorem run_tiling (a : Run (.ofBytes data) ts) :
    Tables.Tiling 0 data.size (ts.map Table.extent) :=
  Proofs.Dwarf.Info.Traversal.run_tiling a

/-- No alternative segmentation of the same section satisfies the grammar. -/
theorem run_unique {other : List Table} (a : Run (.ofBytes data) ts)
    (b : Run (.ofBytes data) other) : ts = other :=
  Proofs.Dwarf.Info.Traversal.run_unique a b

/-- Neither the start positions nor a list of expected targets are inputs. -/
theorem decode_complete (ok : decode p e sections obj space = .ok idx) :
    Complete p e sections obj space idx :=
  Proofs.Dwarf.Info.Traversal.decode_complete ok

/-- Two partitions of the very same bytes. One groups by unit and
one distinguishes headers, non-null DIEs and null DIEs. -/
theorem layout (h : Complete p e sections obj space idx)
    (src : sections space.sectionId = some data) :
    Tables.Tiling 0 data.size (idx.units.map (fun u => ⟨u.header.id.start, u.header.stop⟩)) ∧
    Tables.Tiling 0 data.size (idx.records.map Record.extent) := by
  obtain ⟨_, _, _, eq, _, cov, _⟩ := h
  cases Option.some.inj (src.symm.trans eq)
  exact ⟨Proofs.Dwarf.Info.Traversal.unit_tiling cov, Proofs.Dwarf.Info.Traversal.info_tiling cov⟩

/-- Exact start lookup for all three record kinds. -/
theorem atStart_iff (h : Complete p e sections obj space idx) {r : Record} {i : Nat} :
    idx.atStart i = some r ↔ r ∈ idx.records ∧ r.extent.start = i :=
  Proofs.Dwarf.Info.Traversal.atStart_iff h

/-- Unit images at the same section position agree through the end of
the contribution. V4 additionally uses the root tag to infer partial units. -/
theorem header_unique {a b : Header} (id : a.id = b.id)
    (ha : a.Encoded e data) (hb : b.Encoded e data) (aa : a.allowed) (ab : b.allowed) :
    a.first = b.first ∧ a.stop = b.stop ∧ a.abbrevOffset = b.abbrevOffset ∧
      a.version = b.version ∧ a.format = b.format ∧ a.addressSize = b.addressSize ∧
      (a.kind.rootTag = b.kind.rootTag → a = b) :=
  Proofs.Dwarf.Info.Traversal.header_unique id ha hb aa ab

/-- The section bytes determine the entire index, even without a decoder
success premise. This includes parent links, attribute values and null DIEs. -/
theorem complete_unique {alt : Index}
    (a : Complete p e sections obj space idx) (b : Complete p e sections obj space alt) :
    idx = alt :=
  Proofs.Dwarf.Info.Traversal.complete_unique a b

/-- Exact lookup against every complete interpretation of the input bytes. -/
theorem atStart_exact (ok : decode p e sections obj space = .ok idx) {n : Nat} {r : Record} :
    idx.atStart n = some r ↔
      ∃ trace, Complete p e sections obj space trace ∧ r ∈ trace.records ∧ r.extent.start = n :=
  Proofs.Dwarf.Info.Traversal.atStart_exact ok

/-- Abbreviation start lookup depends only on the whole abbreviation section. -/
theorem tableAt_exact (ok : decode p e sections obj space = .ok idx) {n : Nat} {t : Table} :
    idx.tableAt n = some t ↔ ∃ abbr ts, sections .abbrev = some abbr ∧
      Run (.ofBytes abbr) ts ∧ t ∈ ts ∧ t.extent.start = n :=
  Proofs.Dwarf.Info.Traversal.tableAt_exact ok

end Silmaril.Dwarf.Info.Traversal
