module

public import Silmaril.Formats.Charsets.TextDecoder.Defs
public import Silmaril.Formats.Charsets.Core.Thms
public import Silmaril.Formats.TextDecoder.Partial.Defs
public import Silmaril.Formats.TextDecoder.Instances.Defs
import Silmaril.Proofs.Formats.Charsets.Core.Basic

/-! Proofs of `Silmaril.Formats.Charsets.TextDecoder.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Charsets.TextDecoder

open Silmaril.Formats.Charsets Silmaril.Formats.TextDecoder

theorem mapM_eq_some_map {f : UInt8 → Option Char} {g : UInt8 → Char} :
    ∀ {bs : List UInt8}, (∀ b ∈ bs, f b = some (g b)) → bs.mapM f = some (bs.map g)
  | [], _ => rfl
  | b :: bs, h => by
    rw [List.mapM_cons, h b (by simp), mapM_eq_some_map (fun x hx => h x (by simp [hx]))]
    rfl

/-- A table whose first `n` entries are `0, 1, …, n - 1` decodes those bytes as Latin-1. -/
theorem decodeByte_of_take {t : SingleByte} {n : Nat} (h : t.codes.toList.take n = List.range n)
    (hn : n ≤ 256) {b : UInt8} (hb : b.toNat < n) : t.decodeByte b = some (Char.ofNat b.toNat) := by
  have hlen : n ≤ t.codes.toList.length := by
    have := congrArg List.length h; simp at this; omega
  have hs : b.toNat < t.codes.size := by simpa using Nat.lt_of_lt_of_le hb hlen
  have he : t.codes.toList[b.toNat]'(by simpa using hs) = b.toNat := by
    have := congrArg (fun l => l[b.toNat]?) h
    simp only [List.getElem?_take, hb, ↓reduceIte, List.getElem?_range] at this
    rw [List.getElem?_eq_getElem (by simpa using hs)] at this
    simpa using this
  rw [SingleByte.decodeByte_eq_some_iff, Core.codeAt_of_lt hs, he]
  have : b.toNat.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, this, Char.ofNatAux]

theorem extends_asciiDec {t : SingleByte} (h : t.codes.toList.take 128 = List.range 128) :
    Extends asciiDec t.toByteTextDecoder := by
  intro bs s hs
  unfold asciiDec Ascii.decode? at hs
  split at hs
  · rename_i hall
    cases hs
    unfold SingleByte.toByteTextDecoder SingleByte.decode
    rw [mapM_eq_some_map (g := fun b => Char.ofNat b.toNat)]
    · rfl
    · intro b hb
      have : b.toNat < 128 := by simpa using List.all_eq_true.1 hall b hb
      exact decodeByte_of_take h (by omega) this
  · simp at hs

theorem eq_latin1Dec {t : SingleByte} (h : t.codes.toList.take 256 = List.range 256) :
    t.toByteTextDecoder = latin1Dec := by
  funext bs
  unfold SingleByte.toByteTextDecoder SingleByte.decode latin1Dec Unicode.latin1
  rw [mapM_eq_some_map (g := fun b => Char.ofNat b.toNat)]
  · rfl
  · intro b _
    exact decodeByte_of_take h le_rfl b.toNat_lt

theorem toPCharDecoder_eq_latin1 {t : SingleByte} (h : t.codes.toList.take 256 = List.range 256) :
    t.toPCharDecoder = totalToPartial.obj latin1CharDec := by
  show (⟨UInt8, t.decodeByte⟩ : PCharDecoder) = ⟨UInt8, some ∘ uint8Latin1⟩
  congr 1
  funext b
  exact decodeByte_of_take h le_rfl b.toNat_lt

theorem injOnDom {t : SingleByte} (h : t.isInjective = true) : InjOnDom t.toByteTextDecoder :=
  fun _ _ _ hu hv => SingleByte.decode_injective h hu hv

theorem isTotal {t : SingleByte} (h : t.isTotal = true) : IsTotal t.toByteTextDecoder :=
  SingleByte.decode_isSome_of_isTotal h

theorem coversCodeRange_latin1 {t : SingleByte} (h : t.isLatin1Permutation = true) :
    CoversCodeRange t.decodeByte 0 255 := by
  intro c hc
  obtain ⟨b, hb⟩ := SingleByte.exists_decodeByte_of_isLatin1Permutation h c (by
    simp only [Set.mem_Icc] at hc; omega)
  exact ⟨b, hb⟩

theorem decodeByte_latin1Renaming {s d : SingleByte} (hs : s.isLatin1Permutation = true)
    (hd : d.isLatin1Permutation = true) (b : UInt8) :
    d.decodeByte (SingleByte.latin1Renaming s d hs hd b) = s.decodeByte b := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (SingleByte.transcodeByte_of_isLatin1Permutation hs hd b)
  have he : SingleByte.latin1Renaming s d hs hd b = b' := by
    simp [SingleByte.latin1Renaming, hb']
  rw [he]
  unfold SingleByte.transcodeByte at hb'
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb'
  obtain ⟨c, hc, hcb⟩ := hb'
  rw [hc, SingleByte.decodeByte_of_encodeChar (SingleByte.size_of_isLatin1Permutation hd).le hcb]

theorem decodeChars_nil (d : CodewordDecoder) : d.decodeChars [] = some [] := by
  rw [CodewordDecoder.decodeChars]; rfl

theorem shiftJis_next_ascii {p : ShiftJis.Profile} (hp : p ≠ .jisX0208) {b : UInt8}
    (hb : b.toNat < 0x80) (rest : List UInt8) :
    ShiftJis.next p (b :: rest) = some (Char.ofNat b.toNat, rest) := by
  have h1 : ¬ (0x81 : UInt8) ≤ b := by rw [UInt8.le_iff_toNat_le]; simp; omega
  have h2 : ¬ (0xE0 : UInt8) ≤ b := by rw [UInt8.le_iff_toNat_le]; simp; omega
  have h3 : b < 0x80 := by rw [UInt8.lt_iff_toNat_lt]; simpa using hb
  have h4 : b ≤ 0x80 := by rw [UInt8.le_iff_toNat_le]; simp; omega
  have hl : p.isLead b = false := by
    cases p <;> simp [ShiftJis.Profile.isLead, h1, h2]
  have hs : p.single b = some (Char.ofNat b.toNat) := by
    cases p
    · exact absurd rfl hp
    · simp [ShiftJis.Profile.single, h3]
    · simp [ShiftJis.Profile.single, h4]
  simp only [ShiftJis.next, hl, Bool.false_eq_true, ↓reduceIte, hs, Option.map_some]

theorem shiftJis_decodeChars_ascii {p : ShiftJis.Profile} (hp : p ≠ .jisX0208) :
    ∀ {bs : List UInt8}, (∀ b ∈ bs, b.toNat < 0x80) →
      (ShiftJis.decoder p).decodeChars bs = some (bs.map fun b => Char.ofNat b.toNat)
  | [], _ => decodeChars_nil _
  | b :: bs, h => by
    rw [CodewordDecoder.decodeChars_of_ne_nil (by simp)]
    have hn : (ShiftJis.decoder p).next (b :: bs) = some (Char.ofNat b.toNat, bs) :=
      shiftJis_next_ascii hp (h b (by simp)) bs
    rw [hn, Option.bind_some,
      shiftJis_decodeChars_ascii hp (fun x hx => h x (by simp [hx]))]
    rfl

theorem shiftJis_extends_asciiDec {p : ShiftJis.Profile} (hp : p ≠ .jisX0208) :
    Extends asciiDec (ShiftJis.decoder p).toByteTextDecoder := by
  intro bs s hs
  unfold asciiDec Ascii.decode? at hs
  split at hs
  · rename_i hall
    cases hs
    unfold CodewordDecoder.toByteTextDecoder CodewordDecoder.decode
    rw [shiftJis_decodeChars_ascii hp (fun b hb => by simpa using List.all_eq_true.1 hall b hb)]
    rfl
  · simp at hs

theorem shiftJis_jisX0208_yen :
    (ShiftJis.decoder .jisX0208).toByteTextDecoder [0x5C] = some "¥" := by
  unfold CodewordDecoder.toByteTextDecoder CodewordDecoder.decode
  rw [CodewordDecoder.decodeChars_of_ne_nil (by simp)]
  have : (ShiftJis.decoder .jisX0208).next [0x5C] = some ('¥', []) := by decide
  rw [this, Option.bind_some, decodeChars_nil]
  rfl

end Silmaril.Proofs.Formats.Charsets.TextDecoder

end
