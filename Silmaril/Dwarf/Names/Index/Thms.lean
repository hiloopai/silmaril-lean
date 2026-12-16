module

public import Silmaril.Dwarf.Names.Index.Defs
public import Silmaril.Dwarf.Names.Folding.Thms
import Silmaril.Proofs.Dwarf.Names.Grammar
import Silmaril.Proofs.Dwarf.Names.Index

/-! # Successful lookup-table decoding and exact byte consumption -/

public section
namespace Silmaril.Dwarf.Names.Index
open Wire

/-- Every hashed group has a stored DJB word for its folded UTF-8 spelling. -/
theorem Table.HashValid.hashAt {t : Table} {i : Nat} {g : Group}
    (valid : t.HashValid) (hashed : t.buckets ≠ []) (atGroup : t.groups[i]? = some g) :
    ∃ n, t.hashes[i]? = some n ∧ Folding.HasHash g.name n :=
  Proofs.Dwarf.Names.hashAt valid hashed atGroup

theorem Rule.parser_iff {α : Type} (r : Rule α) (c : Cursor) (x : α) (d : Cursor) :
    r.parser.run c = .ok (x, d) ↔ r.encodes c x d :=
  Proofs.Dwarf.Names.parser_iff r c x d

theorem framed_iff {α : Type} (e : Endian) (r : Format → Rule α)
    (c : Cursor) (x : α) (d : Cursor) :
    (framed e r).parser.run c = .ok (x, d) ↔
      ∃ f n mid body stop, LengthFields e f c n mid ∧ Partition mid body d n ∧
        (r f).encodes body x stop ∧ stop.pos = stop.limit :=
  Proofs.Dwarf.Names.framed_iff e r c x d

theorem readPublic_iff (e : Endian) (c d : Cursor) (s : PublicSet) :
    (readPublic e).run c = .ok (s, d) ↔
      ∃ f n mid body stop, LengthFields e f c n mid ∧ Partition mid body d n ∧
        (publicBody e f).encodes body s stop ∧ stop.pos = stop.limit :=
  framed_iff e (publicBody e) c s d

theorem read_iff (e : Endian) (str : ByteArray) (profile : Profile) (c d : Cursor) (t : Table) :
    (read e str profile).run c = .ok (t, d) ↔ Encodes e str profile c t d :=
  Proofs.Dwarf.Names.read_iff e str profile c d t

theorem Encodes.span {e : Endian} {str : ByteArray} {profile : Profile} {c d : Cursor} {t : Table}
    (h : Encodes e str profile c t d) :
    c.pos < d.pos ∧ d.pos ≤ c.limit ∧ d.limit = c.limit ∧ d.data = c.data :=
  Proofs.Dwarf.Names.span h

theorem Table.lookup_iff (t : Table) (name : List UInt8) (x : Entry) :
    x ∈ t.lookup name ↔ ∃ g ∈ t.groups, g.name = name ∧ x ∈ g.entries := by
  simp [Table.lookup, and_assoc]

end Silmaril.Dwarf.Names.Index
end
