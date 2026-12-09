module

public import Silmaril.Formats.Charsets.Core.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin

/-! Proofs of `Silmaril.Formats.Charsets.Core.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Charsets.Core

open Silmaril.Formats.Charsets

theorem scalar?_eq_some_iff {n : Nat} {c : Char} : scalar? n = some c ↔ n = c.toNat := by
  unfold scalar?
  split
  · constructor
    · rintro ⟨⟩; rfl
    · rintro rfl
      congr 1
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact h c.valid

theorem decodeByte_eq_some_iff {t : SingleByte} {b : UInt8} {c : Char} :
    t.decodeByte b = some c ↔ t.codeAt b.toNat = c.toNat :=
  scalar?_eq_some_iff

theorem scalar?_undef : scalar? undef = none := by decide

theorem codeAt_eq (t : SingleByte) (i : Nat) :
    t.codeAt i = if h : i < t.codes.size then t.codes.toList[i]'(by simpa using h) else undef := by
  unfold SingleByte.codeAt
  split <;> simp_all

theorem codeAt_of_lt {t : SingleByte} {i : Nat} (h : i < t.codes.size) :
    t.codeAt i = t.codes.toList[i]'(by simpa using h) := by
  simp [SingleByte.codeAt, h]

/-- An assigned byte is inside the table. -/
theorem lt_size_of_scalar? {t : SingleByte} {i : Nat} {c : Char} (h : scalar? (t.codeAt i) = some c) :
    i < t.codes.size := by
  rw [codeAt_eq] at h
  split at h
  · assumption
  · simp [scalar?_undef] at h

theorem decodeByte_isSome_of_isTotal {t : SingleByte} (h : t.isTotal = true) (b : UInt8) :
    (t.decodeByte b).isSome := by
  unfold SingleByte.isTotal at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hb : b.toNat < t.codes.size := h.1 ▸ b.toNat_lt
  unfold SingleByte.decodeByte
  rw [codeAt_of_lt hb]
  exact h.2 _ (List.getElem_mem _)

theorem foldl_seenStep_none (l : List Nat) : l.foldl SingleByte.seenStep none = none := by
  induction l with
  | nil => rfl
  | cons n l ih => simpa [List.foldl, SingleByte.seenStep] using ih

theorem nodup_of_foldl_seenStep :
    ∀ (l : List Nat) (s : Nat), (l.foldl SingleByte.seenStep (some s)).isSome →
      (l.filter fun n => (scalar? n).isSome).Nodup ∧
        ∀ x ∈ l.filter (fun n => (scalar? n).isSome), s.testBit x = false
  | [], _, _ => by simp
  | n :: l, s, h => by
    simp only [List.foldl, SingleByte.seenStep, Option.bind_some] at h
    by_cases hn : (scalar? n).isSome
    · simp only [hn, ↓reduceIte] at h
      by_cases hs : s.testBit n
      · simp [hs, foldl_seenStep_none] at h
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hnd, hx⟩ := nodup_of_foldl_seenStep l _ h
        have hbit : ∀ x, (s ||| 2 ^ n).testBit x = false → s.testBit x = false := by
          intro x hx; rw [Nat.testBit_or] at hx; simp_all
        refine ⟨?_, ?_⟩
        · simp only [List.filter_cons, hn, ↓reduceIte, List.nodup_cons]
          refine ⟨fun hm => ?_, hnd⟩
          have := hx n hm
          rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
          simp at this
        · intro x hm
          simp only [List.filter_cons, hn, ↓reduceIte, List.mem_cons] at hm
          rcases hm with rfl | hm
          · simpa using hs
          · exact hbit x (hx x hm)
    · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.filter_cons, hn, Bool.false_eq_true, ↓reduceIte]
      exact nodup_of_foldl_seenStep l s h

theorem nodup_of_isInjective {t : SingleByte} (h : t.isInjective = true) :
    (t.codes.toList.filter fun n => (scalar? n).isSome).Nodup :=
  (nodup_of_foldl_seenStep t.codes.toList 0 h).1

theorem codeAt_injective {t : SingleByte} (h : t.isInjective = true) {i j : Nat} {c : Char}
    (hi : scalar? (t.codeAt i) = some c) (hj : scalar? (t.codeAt j) = some c) : i = j := by
  have hp := List.pairwise_iff_getElem.1 (List.pairwise_filter.1 (nodup_of_isInjective h))
  have hi' := lt_size_of_scalar? hi
  have hj' := lt_size_of_scalar? hj
  rw [codeAt_of_lt hi'] at hi
  rw [codeAt_of_lt hj'] at hj
  have hv : (scalar? c.toNat).isSome := by
    rw [Option.isSome_iff_exists]; exact ⟨c, scalar?_eq_some_iff.2 rfl⟩
  have ei := scalar?_eq_some_iff.1 hi
  have ej := scalar?_eq_some_iff.1 hj
  have key : ∀ x y (hx : x < t.codes.size) (hy : y < t.codes.size), x < y →
      t.codes.toList[x]'(by simpa using hx) = c.toNat →
      t.codes.toList[y]'(by simpa using hy) = c.toNat → False := by
    intro x y hx hy hxy ex ey
    have := hp x y (by simpa using hx) (by simpa using hy) hxy
    rw [ex, ey] at this
    exact this hv hv rfl
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (key i j hi' hj' hij ei ej).elim
  · exact hij
  · exact (key j i hj' hi' hij ej ei).elim

theorem decodeByte_injective {t : SingleByte} (h : t.isInjective = true) {a b : UInt8} {c : Char}
    (ha : t.decodeByte a = some c) (hb : t.decodeByte b = some c) : a = b :=
  UInt8.toNat_inj.1 (codeAt_injective h ha hb)

theorem decode_eq_some_iff {t : SingleByte} {bs : List UInt8} {s : String} :
    t.decode bs = some s ↔ bs.mapM t.decodeByte = some s.toList := by
  unfold SingleByte.decode
  constructor
  · intro h
    rcases Option.map_eq_some_iff.1 h with ⟨cs, hcs, rfl⟩
    simpa using hcs
  · intro h; simp [h]

theorem mapM_decodeByte_injective {t : SingleByte} (h : t.isInjective = true) :
    ∀ {u v : List UInt8} {cs : List Char},
      u.mapM t.decodeByte = some cs → v.mapM t.decodeByte = some cs → u = v
  | [], [], _, _, _ => rfl
  | [], b :: v, cs, hu, hv => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hu
    subst hu
    simp [Option.bind_eq_some_iff] at hv
  | a :: u, [], cs, hu, hv => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hv
    subst hv
    simp [Option.bind_eq_some_iff] at hu
  | a :: u, b :: v, cs, hu, hv => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hu hv
    obtain ⟨c, hc, cs₁, hcs₁, rfl⟩ := hu
    obtain ⟨d, hd, cs₂, hcs₂, he⟩ := hv
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rw [decodeByte_injective h hc hd, mapM_decodeByte_injective h hcs₁ hcs₂]

theorem decode_injective {t : SingleByte} (h : t.isInjective = true) {u v : List UInt8}
    {s : String} (hu : t.decode u = some s) (hv : t.decode v = some s) : u = v :=
  mapM_decodeByte_injective h (decode_eq_some_iff.1 hu) (decode_eq_some_iff.1 hv)

theorem decode_isSome_of_isTotal {t : SingleByte} (h : t.isTotal = true) :
    ∀ bs : List UInt8, (t.decode bs).isSome
  | [] => rfl
  | b :: bs => by
    have hb := decodeByte_isSome_of_isTotal h b
    have hbs := decode_isSome_of_isTotal h bs
    rw [Option.isSome_iff_exists] at hb
    obtain ⟨c, hc⟩ := hb
    unfold SingleByte.decode at hbs ⊢
    rw [Option.isSome_map] at hbs ⊢
    rw [Option.isSome_iff_exists] at hbs
    obtain ⟨cs, hcs⟩ := hbs
    simp [hc, hcs]

theorem decodeChars_of_ne_nil {d : CodewordDecoder} {bs : List UInt8} (h : bs ≠ []) :
    d.decodeChars bs = (d.next bs).bind fun p => (d.decodeChars p.2).map (p.1 :: ·) := by
  rw [CodewordDecoder.decodeChars]
  have : bs.isEmpty = false := by cases bs <;> simp_all
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

theorem toCodewordDecoder_decodeChars (t : SingleByte) :
    ∀ bs : List UInt8, t.toCodewordDecoder.decodeChars bs = bs.mapM t.decodeByte
  | [] => by simp [CodewordDecoder.decodeChars]
  | b :: bs => by
    rw [decodeChars_of_ne_nil (by simp)]
    have hn : t.toCodewordDecoder.next (b :: bs) = (t.decodeByte b).map (·, bs) := rfl
    rw [hn, List.mapM_cons]
    cases h₁ : t.decodeByte b <;> cases h₂ : List.mapM t.decodeByte bs <;>
      simp [toCodewordDecoder_decodeChars t bs, h₂]

theorem toCodewordDecoder_decode (t : SingleByte) (bs : List UInt8) :
    t.toCodewordDecoder.decode bs = t.decode bs := by
  simp [CodewordDecoder.decode, SingleByte.decode, toCodewordDecoder_decodeChars]

/-! ## Encoding and permutations of ISO/IEC 8859-1 -/

theorem encodeChar_eq_some_of_decodeByte {t : SingleByte} (h : t.isInjective = true) {b : UInt8}
    {c : Char} (hb : t.decodeByte b = some c) : t.encodeChar c = some b := by
  have hlt := lt_size_of_scalar? hb
  have hb' := hb
  unfold SingleByte.decodeByte at hb'
  rw [codeAt_of_lt hlt] at hb'
  have hv := scalar?_eq_some_iff.1 hb'
  have hs : (t.codes.toList.findIdx? (· == c.toNat)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨t.codes.toList[b.toNat]'(by simpa using hlt), List.getElem_mem _, by simp [hv]⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨hil, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  have hci : scalar? (t.codeAt i) = some c := by
    rw [codeAt_of_lt (by simpa using hil)]
    exact scalar?_eq_some_iff.2 (by simpa using hpi)
  have := codeAt_injective h hci hb
  unfold SingleByte.encodeChar
  rw [hi, this]
  simp

theorem decodeByte_of_encodeChar {t : SingleByte} (hs : t.codes.size ≤ 256) {b : UInt8} {c : Char}
    (h : t.encodeChar c = some b) : t.decodeByte b = some c := by
  unfold SingleByte.encodeChar at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hil, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  have hil' : i < t.codes.size := by simpa using hil
  have hn : i.toUInt8.toNat = i := by simp; omega
  unfold SingleByte.decodeByte
  rw [hn, codeAt_of_lt hil']
  exact scalar?_eq_some_iff.2 (by simpa using hpi)

theorem isTotal_of_isLatin1Permutation {t : SingleByte} (h : t.isLatin1Permutation = true) :
    t.isTotal = true := by
  unfold SingleByte.isLatin1Permutation at h; simp_all

theorem isInjective_of_isLatin1Permutation {t : SingleByte} (h : t.isLatin1Permutation = true) :
    t.isInjective = true := by
  unfold SingleByte.isLatin1Permutation at h; simp_all

theorem size_of_isTotal {t : SingleByte} (h : t.isTotal = true) : t.codes.size = 256 := by
  unfold SingleByte.isTotal at h; simp_all

theorem codeAt_lt_of_isLatin1Permutation {t : SingleByte} (h : t.isLatin1Permutation = true)
    (i : Nat) (hi : i < 256) : t.codeAt i < 256 := by
  have hsize := size_of_isTotal (isTotal_of_isLatin1Permutation h)
  unfold SingleByte.isLatin1Permutation at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [codeAt_of_lt (by omega)]
  exact h.2 _ (List.getElem_mem _)

theorem exists_decodeByte_of_isLatin1Permutation {t : SingleByte}
    (h : t.isLatin1Permutation = true) (c : Char) (hc : c.toNat < 256) :
    ∃ b, t.decodeByte b = some c := by
  have htot := isTotal_of_isLatin1Permutation h
  let f : Fin 256 → Fin 256 := fun i => ⟨t.codeAt i, codeAt_lt_of_isLatin1Permutation h i i.2⟩
  have hdec : ∀ i : Fin 256, scalar? (t.codeAt i) = some (Char.ofNat (t.codeAt i)) := by
    intro i
    have := decodeByte_isSome_of_isTotal htot i.val.toUInt8
    have hn : i.val.toUInt8.toNat = i.val := by simp
    unfold SingleByte.decodeByte at this
    rw [hn, Option.isSome_iff_exists] at this
    obtain ⟨d, hd⟩ := this
    rw [hd, scalar?_eq_some_iff.1 hd]
    simp
  have hf : Function.Injective f := by
    intro i j hij
    have e : t.codeAt i = t.codeAt j := congrArg Fin.val hij
    have hi : scalar? (t.codeAt i) = some (Char.ofNat (t.codeAt j)) := by rw [← e]; exact hdec i
    have hj := hdec j
    exact Fin.ext (codeAt_injective (isInjective_of_isLatin1Permutation h) hi hj)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf ⟨c.toNat, hc⟩
  refine ⟨i.val.toUInt8, ?_⟩
  have hn : i.val.toUInt8.toNat = i.val := by simp
  have e : t.codeAt i = c.toNat := congrArg Fin.val hi
  unfold SingleByte.decodeByte
  rw [hn, e]
  exact scalar?_eq_some_iff.2 rfl

theorem decodeByte_lt_of_isLatin1Permutation {t : SingleByte} (h : t.isLatin1Permutation = true)
    {b : UInt8} {c : Char} (hb : t.decodeByte b = some c) : c.toNat < 256 := by
  have := codeAt_lt_of_isLatin1Permutation h b.toNat b.toNat_lt
  unfold SingleByte.decodeByte at hb
  rw [scalar?_eq_some_iff.1 hb] at this
  exact this

theorem transcodeByte_isSome {s d : SingleByte} (hs : s.isTotal = true)
    (hsd : ∀ c ∈ s.repertoire, ∃ b, d.decodeByte b = some c) (hd : d.isInjective = true)
    (b : UInt8) : (s.transcodeByte d b).isSome := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (decodeByte_isSome_of_isTotal hs b)
  have hmem : c ∈ s.repertoire := by
    unfold SingleByte.repertoire
    rw [List.mem_filterMap]
    have hlt := lt_size_of_scalar? hc
    refine ⟨_, List.getElem_mem (n := b.toNat) (by simpa using hlt), ?_⟩
    have := hc
    unfold SingleByte.decodeByte at this
    rwa [codeAt_of_lt hlt] at this
  obtain ⟨b', hb'⟩ := hsd c hmem
  unfold SingleByte.transcodeByte
  rw [hc, Option.bind_eq_bind, Option.bind_some, encodeChar_eq_some_of_decodeByte hd hb']
  rfl

theorem transcodeByte_inverse {s d : SingleByte} (hs : s.isInjective = true)
    (hd : d.codes.size ≤ 256) {a b : UInt8} (h : s.transcodeByte d a = some b) :
    d.transcodeByte s b = some a := by
  unfold SingleByte.transcodeByte at h ⊢
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, hcb⟩ := h
  rw [decodeByte_of_encodeChar hd hcb, Option.bind_eq_bind, Option.bind_some,
    encodeChar_eq_some_of_decodeByte hs hc]

theorem transcodeByte_of_isLatin1Permutation {s d : SingleByte}
    (hs : s.isLatin1Permutation = true) (hd : d.isLatin1Permutation = true) (b : UInt8) :
    (s.transcodeByte d b).isSome := by
  refine transcodeByte_isSome (isTotal_of_isLatin1Permutation hs) (fun c hc => ?_)
    (isInjective_of_isLatin1Permutation hd) b
  unfold SingleByte.repertoire at hc
  obtain ⟨n, hn, hnc⟩ := List.mem_filterMap.1 hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  have hsize := size_of_isTotal (isTotal_of_isLatin1Permutation hs)
  have hlt := codeAt_lt_of_isLatin1Permutation hs i (by simpa [hsize] using hi)
  rw [codeAt_of_lt (by simpa using hi)] at hlt
  rw [scalar?_eq_some_iff.1 hnc] at hlt
  exact exists_decodeByte_of_isLatin1Permutation hd c hlt

end Silmaril.Proofs.Formats.Charsets.Core

end
