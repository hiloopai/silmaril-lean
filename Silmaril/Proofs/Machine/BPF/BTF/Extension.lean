module

public import Silmaril.Machine.BPF.BTF.Extension
import Silmaril.Proofs.Machine.BPF.BTF.Wire

public section

namespace Silmaril.Proofs.Machine.BPF.BTF
open Silmaril.Machine.BPF.BTF Wire

theorem code (k : CoreKind) : CoreKind.ofCode k.code = some k := by cases k <;> rfl

theorem core (r : CoreRelo) (ws : Words) :
    readCoreRelo (r.words ++ ws) = some (r, ws) := by simp [readCoreRelo, CoreRelo.words, code]

theorem sec {α : Type} (put : α → Words) (get : Reader Nat α)
    (inv : ∀ a tail, get (put a ++ tail) = some (a, tail))
    (s : SecInfo α) (tail : Words) (h : !s.records.isEmpty) :
    readSec get (s.words put ++ tail) = some (s, tail) := by
  have hh := many put get s.records tail (fun a _ => inv a)
  simp at h
  simp [SecInfo.words, readSec, guard, h, hh]

theorem sub {α : Type} (put : α → Words) (get : Reader Nat α)
    (inv : ∀ a tail, get (put a ++ tail) = some (a, tail))
    (size : Nat) (ss : List (SecInfo α)) (h : populated ss) :
    getSub size get (putSub size put ss) = some ss := by
  by_cases he : ss = []
  · simp [he, getSub, putSub]
  have hn : ss.flatMap (SecInfo.words put) ≠ [] := by
    cases ss <;> simp_all [SecInfo.words]
  have ha := allRecords (SecInfo.words put) (readSec get) ss _
    (fun s hs t => sec put get inv s t (List.all_eq_true.mp h s hs))
    (by simp [SecInfo.words]) (Nat.le_refl _)
  simp [getSub, putSub, he, hn, guard, ha, -List.length_flatMap]

theorem extBody (x : Ext) (e : Endian) (h : x.wireFits) :
    readExtBody e (x.funcWords.length * 4) (x.lineWords.length * 4) (x.reloWords.length * 4)
      (putWords e x.funcWords ++ (putWords e x.lineWords ++ putWords e x.reloWords)) = some x := by
  simp only [Ext.wireFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨pf, pl⟩, pc⟩, ⟨⟨⟨_, f⟩, l⟩, c⟩⟩ := h
  have hf := words e x.funcWords (putWords e x.lineWords ++ putWords e x.reloWords) f
  have hl := words e x.lineWords (putWords e x.reloWords) l
  have hc := words e x.reloWords [] c
  rw [List.append_nil] at hc
  have sf := sub FuncInfo.words readFuncInfo (fun _ _ => rfl) 8 x.funcs pf
  have sl := sub LineInfo.words readLineInfo (fun _ _ => rfl) 16 x.lines pl
  have sc := sub CoreRelo.words readCoreRelo core 16 x.relos pc
  simp [readExtBody, guard, hf, hl, hc]
  simp [Ext.funcWords, Ext.lineWords, Ext.reloWords, sf, sl, sc]

theorem extension (e : Endian) (x : Ext) (h : x.wireFits) :
    (encodeExt e x).bind decodeExt = some (e, x) := by
  let body := putWords e x.funcWords ++ (putWords e x.lineWords ++ putWords e x.reloWords)
  have hw : wordsFit x.header := by
    simp only [Ext.wireFits, Bool.and_eq_true] at h
    exact h.2.1.1.1
  have hh := words e x.header body hw
  have head : getWord e (putWords e x.header ++ body) =
      some (32, putWords e x.header.tail ++ body) := by
    simp [Ext.header, putWords, List.append_assoc, word e 32 _ (by decide)]
  simp only [encodeExt, h, guard, List.append_assoc]
  simp [decodeExt, pre]
  change (readExtHeader e (putWords e x.header ++ body)).bind _ = _
  simp only [readExtHeader, head]
  simp [Ext.header] at hh
  simp [Ext.header, hh, offsetFits, guard, body, extBody x e h]

end Silmaril.Proofs.Machine.BPF.BTF
