module

public import Silmaril.Dwarf.Package.Catalog.Defs
public import Silmaril.Dwarf.Package.Units.Thms
public import Silmaril.Dwarf.Types.Entries.Closure.Thms
public import Silmaril.Dwarf.Types.Signatures.Thms
import Silmaril.Proofs.Dwarf.Package.Catalog.Check
import Silmaril.Proofs.Dwarf.Package.Catalog.Identity
import Silmaril.Proofs.Dwarf.Package.Catalog.References
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Dwarf.Package
open Types.Entries.Closure (Table Compiler)

variable {src : Input} {cfg : Config} {b : Bundle}

/-- Success covers both index images, every original split unit and all primary signatures. -/
theorem read_sound (h : Package.read src cfg = .ok b) :
    b.src = src ∧ b.config = cfg ∧ b.Valid :=
  Proofs.Dwarf.Package.Catalog.valid h

/-- The same supplied section table backs both indexes and every partition. -/
theorem readSections_sound {obj : Nat} {e : Wire.Endian} {sections : Sections}
    (h : readSections obj e sections cfg = .ok b) :
    ∃ cu, sections .cuIndex = some cu ∧ b.src = ⟨obj, e, sections, cu, sections .tuIndex⟩ ∧
      b.config = cfg ∧ b.Valid := by
  unfold readSections at h
  split at h <;> first | contradiction | exact ⟨_, by assumption, read_sound h⟩

/-- Both actual units are uniquely paired and the skeleton is backed by executable bytes. -/
theorem Bundle.pair_sound {exe : Executable} {pos id : Nat} {pair : Pair}
    (ok : b.pair exe pos id = .ok pair) : pair.Backed b exe pos id :=
  Proofs.Dwarf.Package.Catalog.pairing ok

/-- The selected source links to the root of an independently checked storage closure. -/
theorem Bundle.verifyType_sound {source target : Info.Target} {expected : Nat}
    {origin : Types.BitOrigin}
    {key : Table → Nat → Nat} {ir : Compiler} {t : Table}
    (h : b.verifyType source expected origin key ir = .ok (target, t)) :
    source ∈ Types.Entries.Closure.catalogEntries b.info.catalog ∧
    (∃ a ref, source.die.attribute 0x49 = some a ∧ a.reference? = some ref ∧
      Types.Signatures.Linked b.types source.owner.header.id ref target) ∧
    t.Complies b.info [target] origin b.config.profile ∧ t.Agrees (key t) ir ∧
    ∃ i : Nat, t.targets[i]? = some target ∧ t.graph.Correct i (key t) ir.shapes expected :=
  Proofs.Dwarf.Package.Catalog.storage h

/-- A split unit keeps its physical object, partition base, extent and kind. -/
theorem UnitRow.Backed.origin {r : UnitRow} {src : Input} {d : Directory} {p : Info.Profile}
    (h : r.Backed src d p) :
    ∃ x, d.cell? r.key .info = some x ∧
      r.unit.header.id = ⟨src.objectId, .dwo, x.start.value⟩ ∧ r.unit.header.stop = x.stop ∧
      r.unit.header.kind = r.raw.header.kind ∧ r.key.matches r.raw.header.kind :=
  Proofs.Dwarf.Package.Catalog.origin h

/-- Every TU index key identifies a recomputed primary at its exact package offset. -/
theorem Bundle.Valid.primary {sig : Nat} (h : b.Valid) (hs : sig ∈ b.dir.tu.rows.toList) :
    ∃ r ∈ b.rows, ∃ x n t, r.key = ⟨.tu, sig⟩ ∧ b.dir.cell? r.key .info = some x ∧
      r.raw.header.kind = .splitType sig n ∧ r.unit.header.kind = .splitType sig n ∧
      Types.Signatures.Primary b.types r.unit t ∧ t.die.pos = x.start.value + n :=
  Proofs.Dwarf.Package.Catalog.primary h hs

/-- Inherited attributes retain the skeleton identity and never fall back to the split unit. -/
theorem Pair.inherits (pair : Pair) {name : Nat} (h : name ∈ inherited) :
    pair.attribute? name = (pair.skeleton.root.attribute name).map
      (fun a => (pair.skeleton.header.id, a)) := by
  simp [Pair.attribute?, h]

/-- Other attributes, including string and range bases, belong to the split unit alone. -/
theorem Pair.owns (pair : Pair) {name : Nat} (h : name ∉ inherited) :
    pair.attribute? name = (pair.split.root.attribute name).map
      (fun a => (pair.split.header.id, a)) := by
  simp [Pair.attribute?, h]

variable {r : UnitRow} {raw : Info.Die} {a : Info.Attribute} {ref : Info.Reference}

/-- Every original reference attribute survives at its translated DIE and
has a uniquely resolved package target. -/
theorem Bundle.Valid.originalReference (valid : b.Valid) (hm : r ∈ b.rows)
    (hd : raw ∈ r.raw.entries) (ha : a ∈ raw.attrs) (hr : a.reference? = some ref) :
    ∃ view ∈ r.unit.entries, view.pos = r.unit.header.id.start + raw.pos ∧ a ∈ view.attrs ∧
      ∃ target, Info.Resolved b.info.catalog r.unit.header.id ref target :=
  Proofs.Dwarf.Package.Catalog.original_ref valid hm hd ha hr

/-- A local reference cannot select a DIE at the same displacement in a
different partition, or a byte in the middle of an entry. -/
theorem Bundle.Valid.unitRelative {n : Nat} (valid : b.Valid) (hm : r ∈ b.rows)
    (hd : raw ∈ r.raw.entries) (ha : a ∈ raw.attrs) (hr : a.reference? = some (.unitRelative n)) :
    ∃ t, Info.Resolved b.info.catalog r.unit.header.id (.unitRelative n) t ∧
      t.owner.header.id = r.unit.header.id ∧ t.die ∈ t.owner.entries ∧
      t.die.pos = r.unit.header.id.start + n := by
  obtain ⟨_, _, _, _, t, ht⟩ := valid.originalReference hm hd ha hr
  exact ⟨t, ht, Info.unitRelative_sound ht⟩

end Silmaril.Dwarf.Package
