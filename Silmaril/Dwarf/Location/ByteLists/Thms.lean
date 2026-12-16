module

public import Silmaril.Dwarf.Location.ByteLists.Defs
import Silmaril.Proofs.Dwarf.Location.ByteLists.Entries
import Silmaril.Proofs.Dwarf.Location.ByteLists.Progress
import Silmaril.Proofs.Dwarf.Location.ByteLists.Grammar
import Silmaril.Proofs.Dwarf.Location.ByteLists.Boundary
import Silmaril.Proofs.Dwarf.Location.ByteLists.Resolve

/-! # DWARF location list grammar and reference verification -/

public section

namespace Silmaril.Dwarf.Location.ByteLists

open Wire (Cursor)

/-- Recognize exactly one wire production, including its counted subcursor. -/
theorem record_iff (v : Version) (s : Size) (c r : Cursor) (row : Record) :
    readRecord v s c = .ok (row, r) ↔ RecordBytes v s c row r :=
  Proofs.Dwarf.Location.ByteLists.record_iff v s c r row

/-- A terminated list advances within the original slice. -/
theorem encoded_moves (v : Version) (s : Size) (c r : Cursor) (ls : RawList)
    (h : Encoded v s c ls r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos < r.pos :=
  Proofs.Dwarf.Location.ByteLists.encoded_moves v s c r ls h

/-- The remaining byte count suffices for every list in the grammar. -/
theorem readList_iff (v : Version) (s : Size) (c r : Cursor) (ls : RawList) :
    readList v s c = .ok (ls, r) ↔ Encoded v s c ls r :=
  Proofs.Dwarf.Location.ByteLists.readList_iff v s c r ls

/-- No byte strictly inside a list is another boundary from the same origin. -/
theorem no_interior {v : Version} {s : Size} {origin c r dst : Cursor} {ls : RawList}
    (hc : Boundary v s origin c) (he : Encoded v s c ls r) (hd : Boundary v s origin dst) :
    dst.pos ≤ c.pos ∨ r.pos ≤ dst.pos :=
  Proofs.Dwarf.Location.ByteLists.no_interior hc he hd

/-- A byte budget suffices to find precisely the complete lists at reachable boundaries. -/
theorem locate_iff (v : Version) (s : Size) (origin : Cursor) (target : Nat) (l : Located) :
    locate v s target origin.remaining origin = .ok l ↔ l.Spec v s origin target :=
  Proofs.Dwarf.Location.ByteLists.locate_iff v s origin target l

/-- Direct and indexed references reach a complete list by consuming whole predecessors. -/
theorem lookup_spec (ctx : Context) (src : Cursor) (ref : ListRef) (l : Located)
    (h : lookup ctx src ref = .ok l) : Referenced ctx src ref l :=
  Proofs.Dwarf.Location.ByteLists.lookup_spec ctx src ref l h

/-- Resolved endpoints meet the address equations and do not wrap. -/
theorem interval_iff (ctx : Context) (base : Option Nat) (f : Form) (a b : Nat) (r : Span) :
    interval ctx base f a b = .ok r ↔
      Endpoints ctx base f a b r ∧ r.lo ≤ r.hi ∧ r.hi < ctx.size.modulus :=
  Proofs.Dwarf.Location.ByteLists.interval_iff ctx base f a b r

/-- Base changes and every successive interval agree with the CU and address resolver. -/
theorem rows_iff (ctx : Context) (base : Option Nat) (xs : List Change) (bs : Blocks) :
    resolveRows ctx base xs = .ok bs ↔ Rows ctx base xs bs :=
  Proofs.Dwarf.Location.ByteLists.rows_iff ctx base xs bs

/-- Every decoded description has an expression block in the referenced list. -/
theorem decode_spec (ctx : Context) (src : Cursor) (ref : ListRef) (base : Option Nat)
    (ls : Locations) (h : decode ctx src ref base = .ok ls) : LocationsFrom ctx src ref base ls :=
  Proofs.Dwarf.Location.ByteLists.decode_spec ctx src ref base ls h

end Silmaril.Dwarf.Location.ByteLists
