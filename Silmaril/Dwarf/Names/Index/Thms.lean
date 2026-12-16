module

public import Silmaril.Dwarf.Names.Index.Defs
import Silmaril.Proofs.Dwarf.Names.Grammar

/-! # Successful lookup-table decoding and exact byte consumption -/

public section
namespace Silmaril.Dwarf.Names.Index
open Wire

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

end Silmaril.Dwarf.Names.Index
end
