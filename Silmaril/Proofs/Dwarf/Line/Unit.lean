module

public import Silmaril.Dwarf.Line.Defs
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Tables.Thms
import Silmaril.Proofs.Dwarf.Line.Decoder
import Silmaril.Proofs.Dwarf.Line.Matrix

public section

namespace Silmaril.Proofs.Dwarf.Line
open Silmaril.Dwarf Silmaril.Dwarf.Line

theorem linkMap_iff {ε α : Type} (m : Except ε α) (f : ε → LinkError) (v : α) :
    m.mapError f = .ok v ↔ m = .ok v := by
  cases m <;> simp [Except.mapError]

theorem root_ok {image : Image} {u : Info.DebugUnit} {code : Nat} {p : Path}
    (ok : rootString image u code = .ok p) : RootString image u code p := by
  unfold rootString at ok
  split at ok
  · contradiction
  · exact ⟨_, by assumption, Info.string_sound ((linkMap_iff ..).mp ok)⟩

theorem stmt_ok {u : Info.DebugUnit} {off : Nat} (ok : stmtOffset u = .ok off) :
    u.root.attribute 0x10 = some ⟨0x10, 0x17, .unsigned off⟩ := by
  unfold stmtOffset at ok
  split at ok <;> simp_all

theorem openUnit_sound {image : Image} {start : Nat} {ut : UnitTable}
    (ok : openUnit image start = .ok ut) : Linked image start ut := by
  simp only [openUnit, ok_bind, linkMap_iff] at ok
  obtain ⟨units, decodeInfo, u, selected, ok⟩ := ok
  by_cases kind : u.header.kind = .compile
  · simp only [kind, ne_eq, not_true_eq_false, ↓reduceIte, ok_bind, linkMap_iff] at ok
    obtain ⟨name, hn, dir, hd, off, ho, b, locate, ⟨t, rest⟩, program, ok⟩ := ok
    dsimp at ok
    split at ok
    · rename_i agree
      cases Except.ok.inj ok
      obtain ⟨bytes, sectionEq, covers, headers⟩ := Info.decode_sound decodeInfo
      have unique := (Info.select_iff ..).mp selected
      obtain ⟨_, id⟩ := Info.selected_mem unique
      obtain ⟨data, heq, payloads⟩ := Info.Payload.decode_payloads decodeInfo
      have equal : bytes = data := Option.some.inj (sectionEq.symm.trans heq)
      subst data
      have owns : OwnsUnit image start u :=
        ⟨bytes, units, sectionEq, covers, fun x hx => ⟨headers x hx, payloads x hx⟩,
          unique, of_decide_eq_true id⟩
      obtain ⟨_, data, blocks, hsec, hs, hb, matchStart, format⟩ := (Tables.locate_iff ..).mp locate
      have points : PointsTo image ⟨u, name, dir, off, t⟩ :=
        ⟨data, blocks, b, rest, hsec, hs, hb, of_decide_eq_true matchStart, format,
          (decode_iff ..).mp program, agree.1⟩
      exact ⟨owns, kind, root_ok hn, root_ok hd, stmt_ok ho, points, agree.2⟩
    · contradiction
  · simp [kind, throw, bind, Except.bind] at ok

end Silmaril.Proofs.Dwarf.Line
