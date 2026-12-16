module

public import Silmaril.Dwarf.Location.RangeLists.Defs
import Silmaril.Proofs.Dwarf.Location.RangeLists.Section
import Silmaril.Proofs.Dwarf.Location.RangeLists.Header
import Silmaril.Proofs.Dwarf.Location.RangeLists.Record
import Silmaril.Proofs.Dwarf.Location.RangeLists.Grammar
import Silmaril.Proofs.Dwarf.Location.RangeLists.Directory
import Silmaril.Proofs.Dwarf.Location.RangeLists.Boundary
import Silmaril.Proofs.Dwarf.Location.RangeLists.Linked

/-! # Checked DWARF range and location references with independent scope evidence -/

public section

namespace Silmaril.Dwarf.Location.RangeLists

open Wire (Cursor)

/-- Use the requested section and, for v5, the selected length-framed contribution. -/
theorem sectionCursor_iff (sections : Sections) (kind : ListKind) (v : Version)
    (fmt : Wire.Format) (ref : ListRef) (c : Wire.Cursor) :
    sectionCursor sections kind v fmt ref = .ok c ↔ Origin sections kind v fmt ref c :=
  Proofs.Dwarf.Location.RangeLists.sectionCursor_iff sections kind v fmt ref c

/-- Recognize precisely the flat DWARF 5 range or location header and bounded payload. -/
theorem header_iff (ctx : Context) (kind : ListKind) (src : Cursor) (t : Table) (next : Cursor) :
    readTable ctx kind src = .ok (t, next) ↔ Header ctx kind src t next :=
  Proofs.Dwarf.Location.RangeLists.header_iff ctx kind src t next

/-- A direct offset or the exact indexed-slot digits identify a bounded payload cursor. -/
theorem resolve_iff (t : Table) (ref : ListRef) (c : Cursor) :
    t.resolve ref = .ok c ↔ At t.lists c.pos c ∧ t.Targets ref c.pos :=
  Proofs.Dwarf.Location.RangeLists.resolve_iff t ref c

/-- Each range entry follows the wire grammar and uses this CU for indexed addresses. -/
theorem record_iff (ctx : Context) (base : Option Nat) (c r : Cursor) (row : Entry) :
    readEntry ctx .ranges base c = .ok (row, r) ↔ RecordBytes ctx base c row r :=
  Proofs.Dwarf.Location.RangeLists.record_iff ctx base c r row

/-- A complete range list consumes at least one byte in the same bounded input. -/
theorem encoded_moves {ctx : Context} {b : Option Nat} {c r : Cursor} {rs : List Span}
    (h : Encoded ctx b c rs r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos < r.pos :=
  Proofs.Dwarf.Location.RangeLists.encoded_moves h

/-- The byte budget suffices for every terminated list with resolvable endpoints. -/
theorem readSpans_iff (ctx : Context) (b : Option Nat) (c r : Cursor) (rs : List Span) :
    readSpans ctx b c = .ok (rs, r) ↔ Encoded ctx b c rs r :=
  Proofs.Dwarf.Location.RangeLists.readSpans_iff ctx b c r rs

/-- The number of offsets scanned equals the four-byte count from the header. -/
theorem slot_count (t : Table) (entries : Cursor) (n : Nat)
    (h : Wire.Partition entries t.offsets t.lists (n * t.format.offsetSize)) :
    slotCount t = n :=
  Proofs.Dwarf.Location.RangeLists.slot_count t entries n h

/-- Resolve consecutive offsets in array order, allowing whole-list aliases. -/
theorem slots_iff (t : Table) (i n : Nat) (ps : List Nat) :
    slots t i n = .ok ps ↔ Slots t i n ps :=
  Proofs.Dwarf.Location.RangeLists.slots_iff t i n ps

/-- Check the section, format, reference and any independent start inventory. -/
theorem directory_iff (s : Input) (kind : ListKind) (ref : ListRef) (d : Directory) :
    directory s kind ref = .ok d ↔ Declared s kind ref d :=
  Proofs.Dwarf.Location.RangeLists.directory_iff s kind ref d

/-- A checked reference names a complete declared list separated from all other starts. -/
theorem lookup_iff (s : Input) (kind : ListKind) (ref : ListRef) (d : Directory) :
    lookup s kind ref = .ok d ↔ Boundary s kind ref d :=
  Proofs.Dwarf.Location.RangeLists.lookup_iff s kind ref d

/-- The target cannot lie strictly inside any complete list at a declared start. -/
theorem no_interior {s : Input} {kind : ListKind} {ref : ListRef} {d : Directory}
    (h : Boundary s kind ref d) {c r : Cursor} (mem : c.pos ∈ d.starts)
    (atStart : At d.payload c.pos c) (list : Complete s kind c r) :
    d.target.pos ≤ c.pos ∨ r.pos ≤ d.target.pos :=
  Proofs.Dwarf.Location.RangeLists.no_interior h mem atStart list

/-- The target belongs to the independent inventory when one is supplied. -/
theorem supplied_spec {s : Input} {kind : ListKind} {ref : ListRef} {d : Directory}
    (h : Boundary s kind ref d) (xs : List Nat) (independent : s.starts = some xs) :
    d.starts = xs ∧ d.target.pos ∈ xs :=
  Proofs.Dwarf.Location.RangeLists.supplied_spec h xs independent

/-- Structural success requires and suffices for the exact grammar and disjoint spans. -/
theorem ranges_iff (s : Input) (ref : ListRef) (rs : List Span) :
    ranges s ref = .ok rs ↔ RangeBytes s ref rs :=
  Proofs.Dwarf.Location.RangeLists.ranges_iff s ref rs

/-- Recover the exact location blocks and optional default at a checked start. -/
theorem locations_iff (s : Input) (ref : ListRef) (ls : Location.Pieces.Locals) :
    locations s ref = .ok ls ↔ LocationBytes s ref ls :=
  Proofs.Dwarf.Location.RangeLists.locations_iff s ref ls

/-- Link typed references exactly when both structural obligations hold. -/
theorem link_iff (claims : Claims) (p : Linked) :
    claims.link = .ok p ↔ p.From claims :=
  Proofs.Dwarf.Location.RangeLists.link_iff claims p

/-- Success gives exact scope coverage and independent frame and local truth at this PC. -/
theorem check_sound (p : Linked) (actual : List Span) (frames : Locations) (m : Machine)
    (base fuel : Nat) (e : Expected) (ok : p.check actual frames m base fuel e = .ok true) :
    p.TrueAt actual frames m base fuel e :=
  Proofs.Dwarf.Location.RangeLists.check_sound p actual frames m base fuel e ok

/-- The released range reader accepts any range list certified by this profile. -/
theorem decodeRanges_of_bytes {s : Input} {ref : ListRef} {rs : List Span}
    (h : RangeBytes s ref rs) : decodeRanges s.ctx s.src ref s.initial = .ok rs :=
  Proofs.Dwarf.Location.RangeLists.decodeRanges_of_bytes h

/-- Lift scope and local evidence to an independently chosen set of live states. -/
theorem linked_verified {State : Type} (live : State → Prop) (machine : State → Machine)
    (base : State → Nat) (expected : State → Expected) (actual : List Span) (frames : Locations)
    (fuel : Nat) (claims : Claims) (p : Linked) (link : claims.link = .ok p)
    (verify : ∀ s, live s → p.check actual frames (machine s) (base s) fuel (expected s) = .ok true) :
    p.From claims ∧ ∀ s, live s → p.TrueAt actual frames (machine s) (base s) fuel (expected s) :=
  ⟨(link_iff ..).mp link, fun s hs => check_sound _ _ _ _ _ _ _ (verify s hs)⟩

end Silmaril.Dwarf.Location.RangeLists
