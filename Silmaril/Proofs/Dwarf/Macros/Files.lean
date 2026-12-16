module

public import Silmaril.Dwarf.Macros.Files
import Silmaril.Dwarf.Line.Thms
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Tables.Thms
import Silmaril.Proofs.Dwarf.Macros.Grammar

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf Silmaril.Dwarf.Macros

variable {image : Line.Image} {start : Nat} {cu : Info.DebugUnit} {ut : Line.UnitTable}

theorem splitCU_sound (ok : splitCU image start = .ok cu) : OwnsSplit image start cu := by
  simp only [splitCU, bind_ok] at ok
  obtain ⟨us, decoded, u, sel, ok⟩ := ok
  split at ok
  · cases Except.ok.inj ok
    have selected := (Info.select_iff ..).mp sel
    have mem := (Info.selected_mem selected).1
    obtain ⟨bs, sec, covered, headers⟩ := Info.decode_sound decoded
    obtain ⟨data, hs, payload⟩ := Info.Payload.decode_payloads decoded
    have eq : bs = data := Option.some.inj (sec.symm.trans hs)
    subst data
    exact ⟨bs, us, _, sec, covered, selected, by assumption, headers _ mem, payload _ mem⟩
  · contradiction

theorem root_sound {code : Nat} {p : Line.Path} (ok : Line.rootString image cu code = .ok p) :
    Line.RootString image cu code p := by
  unfold Line.rootString at ok
  split at ok
  · contradiction
  · exact ⟨_, by assumption, Info.string_sound ((mapError_ok ..).mp ok)⟩

theorem splitTable_sound {off : Nat} (ok : splitTable image cu off = .ok ut) :
    SplitTable image cu off ut := by
  simp only [splitTable, bind_ok, mapError_ok] at ok
  obtain ⟨name, hn, dir, hd, b, locate, ⟨t, rest⟩, prog, ok⟩ := ok
  dsimp at ok
  split at ok
  · rename_i agrees
    cases Except.ok.inj ok
    obtain ⟨_, data, blocks, hsec, hs, hb, found, fmt⟩ := (Tables.locate_iff ..).mp locate
    exact ⟨rfl, rfl, root_sound hn, root_sound hd, agrees.1, agrees.2.1, data, blocks,
      b, rest, hsec, hs, hb, of_decide_eq_true found, fmt, (Line.decode_iff ..).mp prog, agrees.2.2⟩
  · contradiction

variable {h : Line.History} {obs : Line.Inputs}

theorem fileId_sound {n id : Nat} (w : Line.Witnessed h image ut.cu.header.id obs)
    (ok : fileId ut obs n = some id) : FileOrigin ut h obs.invocation n id := by
  unfold fileId at ok
  split at ok
  · rename_i checked
    unfold Line.checkFile at checked
    split at checked
    · rename_i f key j hf hk hj
      cases Option.some.inj (hj.symm.trans ok)
      split at checked
      · contradiction
      · rename_i src hr
        obtain ⟨path, fields⟩ := of_decide_eq_true checked
        exact ⟨src, w.assigned _ _ hj, w.opened _ _ hr,
          f, key, hf, hk, (Line.FileKey.resolvePosix_iff ..).mp path, fields⟩
    · contradiction
  · contradiction

theorem primary_sound (w : Line.Witnessed h image ut.cu.header.id obs)
    (ok : Line.checkPrimary ut obs = true) : PrimaryInput ut h obs.invocation := by
  simp only [Line.checkPrimary] at ok
  split at ok
  · rename_i f src hf hr
    obtain ⟨ha, cwd, name, path⟩ := of_decide_eq_true ok
    exact ⟨src, (w.opened _ _ hr _).mpr rfl, (w.assigned _ _ ha _).mpr rfl,
      (Line.anchor_iff ..).mp cwd, (Line.FileKey.resolvePosix_iff ..).mp path, f, hf, name⟩
  · contradiction

end Silmaril.Proofs.Dwarf.Macros
