module

public import Silmaril.Elf.CAbi.Adapters.Header.Defs
public import Silmaril.Elf.CAbi.Parsing.Thms
public import Silmaril.Prelude.ByteVec.Thms

public section

namespace Silmaril.Proofs.Elf.CAbi.Adapters

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Header Silmaril.Elf.CAbi.Adapters

private theorem mod_mul_256 (a m : Nat) :
    a % 256 + 256 * (a / 256 % m) = a % (256 * m) := by
  have h1 : a = a % 256 + 256 * (a / 256) := (Nat.mod_add_div a 256).symm
  have h2 : a / 256 = a / 256 % m + m * (a / 256 / m) := (Nat.mod_add_div (a / 256) m).symm
  have h3 : a = (a % 256 + 256 * (a / 256 % m)) + 256 * m * (a / 256 / m) := by
    calc a = a % 256 + 256 * (a / 256) := h1
      _ = a % 256 + 256 * (a / 256 % m + m * (a / 256 / m)) := by rw [← h2]
      _ = a % 256 + (256 * (a / 256 % m) + 256 * (m * (a / 256 / m))) := by rw [Nat.mul_add]
      _ = (a % 256 + 256 * (a / 256 % m)) + 256 * m * (a / 256 / m) := by
        rw [Nat.add_assoc, Nat.mul_assoc]
  have hlt : a % 256 + 256 * (a / 256 % m) < 256 * m ∨ m = 0 := by
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      have hlt1 : a % 256 < 256 := Nat.mod_lt a (by omega)
      have hlt2 : a / 256 % m < m := Nat.mod_lt (a / 256) (Nat.pos_of_ne_zero hm)
      have hmul : 256 * (a / 256 % m + 1) ≤ 256 * m := Nat.mul_le_mul_left 256 hlt2
      omega
  rcases hlt with hlt | rfl
  · conv_rhs => rw [h3]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · simpa using h1.symm

private theorem shiftRight_div_256 (n offset : Nat) :
    (n >>> (8 * offset)) / 256 = n >>> (8 * (offset + 1)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]

private theorem byteAt_extract_eq_getByte (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) (i : Nat) (hi : i < headerSize) :
    byteAt bs i =
      some (ByteVec.getByte (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt) ⟨i, hi⟩).toBitVec := by
  have hiBs : i < bs.size := Nat.lt_of_lt_of_le hi h
  have hGetByte :
      ByteVec.getByte (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt) ⟨i, hi⟩ =
        bs[i]'hiBs := by
    rw [ByteVec.getByte_toListLE]
    have hList :
        (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt).toListLE =
          (bs.extract 0 headerSize).data.toList := by
      unfold ByteVec.ofByteArray
      exact ByteVec.toListLE_ofListLE _ _
    simp only [hList]
    have hiExt : i < (bs.extract 0 headerSize).size := by omega
    calc (bs.extract 0 headerSize).data.toList[i]'(by simpa using hiExt)
        = (bs.extract 0 headerSize).data[i]'(by simpa using hiExt) := by
          simp
      _ = (bs.extract 0 headerSize)[i]'hiExt := rfl
      _ = bs[0 + i]'(by omega) := ByteArray.getElem_extract (by omega)
      _ = bs[i]'hiBs := by simp
  rw [hGetByte]
  simp [byteAt, getElem?_pos, hiBs]

private theorem readLE_eq_slice_toNat (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) :
    ∀ width offset (hFits : Span.Fits ⟨offset, width⟩ headerSize),
      readLE bs offset width =
        some (ByteVec.slice (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt)
          ⟨offset, width⟩ hFits).toNat
  | 0, offset, hFits => by
    simp [readLE, Silmaril.Formats.ELF.HeaderSlice.readLE, ByteVec.slice_toNat, Nat.mod_one]
  | width + 1, offset, hFits => by
    have hFitsNat : offset + (width + 1) ≤ headerSize := by
      simpa [Span.Fits, Span.stop] using hFits
    have hOff : offset < headerSize := by
      omega
    have hFitsRest : Span.Fits ⟨offset + 1, width⟩ headerSize := by
      change offset + 1 + width ≤ headerSize
      omega
    have hByte := byteAt_extract_eq_getByte bs h hExt offset hOff
    have hIH := readLE_eq_slice_toNat bs h hExt width (offset + 1) hFitsRest
    set vec := ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt
    have hByteNat :
        (ByteVec.getByte vec ⟨offset, hOff⟩).toBitVec.toNat =
          vec.toNat >>> (8 * offset) % 256 := by
      simpa using ByteVec.getByte_toNat vec ⟨offset, hOff⟩
    simp only [readLE, Silmaril.Formats.ELF.HeaderSlice.readLE] at hIH ⊢
    rw [hByte, hIH]
    simp only [Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq]
    rw [hByteNat, ByteVec.slice_toNat, ByteVec.slice_toNat]
    dsimp only
    rw [← shiftRight_div_256 vec.toNat offset, mod_mul_256]
    congr 1
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

private theorem byteAt_eq_some_readEhdrByte (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) (offset : Nat)
    (hFits : Span.Fits ⟨offset, 1⟩ headerSize) :
    byteAt bs offset =
      some (readEhdrByte (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt) offset hFits) := by
  have hOff : offset < headerSize := by
    have hFitsNat : offset + 1 ≤ headerSize := by
      simpa [Span.Fits, Span.stop] using hFits
    omega
  rw [byteAt_extract_eq_getByte bs h hExt offset hOff]
  rfl

private theorem readHalf_eq_some_readEhdrHalf (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) (offset : Nat)
    (hFits : Span.Fits ⟨offset, 2⟩ headerSize) :
    readHalf bs offset =
      some (readEhdrHalf (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt) offset hFits) := by
  unfold readHalf readEhdrHalf
  rw [readLE_eq_slice_toNat bs h hExt 2 offset hFits]
  simp

private theorem readWord_eq_some_readEhdrWord (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) (offset : Nat)
    (hFits : Span.Fits ⟨offset, 4⟩ headerSize) :
    readWord bs offset =
      some (readEhdrWord (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt) offset hFits) := by
  unfold readWord readEhdrWord
  rw [readLE_eq_slice_toNat bs h hExt 4 offset hFits]
  simp

private theorem readWide_eq_some_readEhdrWide (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) (offset : Nat)
    (hFits : Span.Fits ⟨offset, 8⟩ headerSize) :
    readWide bs offset =
      some (readEhdrWide (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt) offset hFits) := by
  unfold readWide readEhdrWide
  rw [readLE_eq_slice_toNat bs h hExt 8 offset hFits]
  simp

private theorem readIdent_eq_some_decodeEIdent (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) :
    readIdent bs =
      some (decodeEIdent (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt)) := by
  unfold readIdent decodeEIdent
  simp only [
    byteAt_eq_some_readEhdrByte bs h hExt 0 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 1 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 2 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 3 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 4 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 5 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 6 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 7 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 8 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 9 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 10 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 11 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 12 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 13 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 14 (by decide),
    byteAt_eq_some_readEhdrByte bs h hExt 15 (by decide),
    Bind.bind, Option.bind_some, Pure.pure]

theorem parseLE_eq_some_decodeRawEhdr (bs : ByteArray) (h : headerSize ≤ bs.size)
    (hExt : (bs.extract 0 headerSize).size = headerSize) :
    parseLE bs =
      some (decodeRawEhdr (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt)) := by
  unfold parseLE decodeRawEhdr
  simp only [guard, h, ↓reduceIte, Bind.bind, Option.bind_some, Pure.pure,
    readIdent_eq_some_decodeEIdent bs h hExt,
    readHalf_eq_some_readEhdrHalf bs h hExt 16 (by decide),
    readHalf_eq_some_readEhdrHalf bs h hExt 18 (by decide),
    readWord_eq_some_readEhdrWord bs h hExt 20 (by decide),
    readWide_eq_some_readEhdrWide bs h hExt 24 (by decide),
    readWide_eq_some_readEhdrWide bs h hExt 32 (by decide),
    readWide_eq_some_readEhdrWide bs h hExt 40 (by decide),
    readWord_eq_some_readEhdrWord bs h hExt 48 (by decide),
    readHalf_eq_some_readEhdrHalf bs h hExt 52 (by decide),
    readHalf_eq_some_readEhdrHalf bs h hExt 54 (by decide),
    readHalf_eq_some_readEhdrHalf bs h hExt 56 (by decide),
    readHalf_eq_some_readEhdrHalf bs h hExt 58 (by decide),
    readHalf_eq_some_readEhdrHalf bs h hExt 60 (by decide),
    readHalf_eq_some_readEhdrHalf bs h hExt 62 (by decide)]

theorem parseLE_eq_none_of_lt (bs : ByteArray) (h : bs.size < headerSize) :
    parseLE bs = none := by
  unfold parseLE
  have hNot : ¬ (headerSize ≤ bs.size) := by omega
  simp only [guard, hNot, ↓reduceIte]
  rfl

theorem elf64Ehdr_decode_eq_parseLE (bytes : ByteVec headerSize) :
    elf64Ehdr.decode bytes = parseLE bytes.toByteArray := by
  have hSize : bytes.toByteArray.size = headerSize := ByteVec.toByteArray_size bytes
  have hLe : headerSize ≤ bytes.toByteArray.size := by omega
  have hExt : (bytes.toByteArray.extract 0 headerSize).size = headerSize := by
    simp [ByteArray.size_extract, hSize]
  rw [parseLE_eq_some_decodeRawEhdr bytes.toByteArray hLe hExt]
  have hEqExt : bytes.toByteArray.extract 0 headerSize = bytes.toByteArray := by
    simpa [hSize] using (ByteArray.extract_zero_size (b := bytes.toByteArray))
  have hVec :
      ByteVec.ofByteArray headerSize (bytes.toByteArray.extract 0 headerSize) hExt = bytes := by
    have h1 :
        ByteVec.ofByteArray headerSize (bytes.toByteArray.extract 0 headerSize) hExt =
          ByteVec.ofByteArray headerSize bytes.toByteArray hSize := by
      congr 1
    rw [h1]
    exact ByteVec.ofByteArray_toByteArray_of_vec bytes
  rw [hVec]
  rfl

theorem elf64EhdrX86_64_decode_eq_parseStrict (bytes : ByteVec headerSize) :
    elf64EhdrX86_64.decode bytes = parseStrict bytes.toByteArray := by
  change (elf64Ehdr.decode bytes).bind validateX86_64 =
    (parseLE bytes.toByteArray).bind validateX86_64
  rw [elf64Ehdr_decode_eq_parseLE]

theorem elf64Ehdr_decodePrefixByteArray_toOption_fst (bs : ByteArray) :
    (elf64Ehdr.decodePrefixByteArray bs).toOption.map Prod.fst = parseLE bs := by
  by_cases h : headerSize ≤ bs.size
  · have hExt : (bs.extract 0 headerSize).size = headerSize := by
      simp [ByteArray.size_extract, Nat.min_eq_left h]
    rw [parseLE_eq_some_decodeRawEhdr bs h hExt]
    simp [Decoder.decodePrefixByteArray, elf64Ehdr, Decoder.total, h, Except.toOption]
  · have hLt : bs.size < headerSize := by omega
    rw [parseLE_eq_none_of_lt bs hLt]
    simp [Decoder.decodePrefixByteArray, elf64Ehdr, Decoder.total, h, Except.toOption]

theorem elf64EhdrX86_64_decodePrefixByteArray_toOption_fst (bs : ByteArray) :
    (elf64EhdrX86_64.decodePrefixByteArray bs).toOption.map Prod.fst = parseStrict bs := by
  by_cases h : headerSize ≤ bs.size
  · have hExt : (bs.extract 0 headerSize).size = headerSize := by
      simp [ByteArray.size_extract, Nat.min_eq_left h]
    have hParse : parseStrict bs =
        validateX86_64 (decodeRawEhdr (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt)) := by
      change (parseLE bs).bind validateX86_64 = _
      rw [parseLE_eq_some_decodeRawEhdr bs h hExt]
      rfl
    rw [hParse]
    unfold Decoder.decodePrefixByteArray
    simp only [elf64EhdrX86_64, Decoder.map?, elf64Ehdr, Decoder.total, h, ↓reduceDIte,
      Option.bind_some]
    cases hv : validateX86_64 (decodeRawEhdr (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt)) <;>
      simp [Except.toOption]
  · have hLt : bs.size < headerSize := by omega
    have hParse : parseStrict bs = none := by
      change (parseLE bs).bind validateX86_64 = none
      rw [parseLE_eq_none_of_lt bs hLt]
      rfl
    rw [hParse]
    simp [Decoder.decodePrefixByteArray, elf64EhdrX86_64, Decoder.map?, elf64Ehdr, Decoder.total,
      h, Except.toOption]

theorem elf64Ehdr_decodePrefixByteArray_of_ge (bs : ByteArray) (h : headerSize ≤ bs.size) :
    ∃ hdr, elf64Ehdr.decodePrefixByteArray bs = .ok (hdr, bs.extract headerSize bs.size) ∧
      parseLE bs = some hdr := by
  have hExt : (bs.extract 0 headerSize).size = headerSize := by
    simp [ByteArray.size_extract, Nat.min_eq_left h]
  refine ⟨decodeRawEhdr (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt), ?_, ?_⟩
  · simp [Decoder.decodePrefixByteArray, elf64Ehdr, Decoder.total, h]
  · exact parseLE_eq_some_decodeRawEhdr bs h hExt

theorem elf64EhdrX86_64_decodePrefixByteArray_eq_ok_iff (bs : ByteArray) (h : headerSize ≤ bs.size)
    (v : X86_64Ehdr) (rest : ByteArray) :
    elf64EhdrX86_64.decodePrefixByteArray bs = .ok (v, rest) ↔
      parseStrict bs = some v ∧ rest = bs.extract headerSize bs.size := by
  have hExt : (bs.extract 0 headerSize).size = headerSize := by
    simp [ByteArray.size_extract, Nat.min_eq_left h]
  have hParse : parseStrict bs =
      validateX86_64 (decodeRawEhdr (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt)) := by
    change (parseLE bs).bind validateX86_64 = _
    rw [parseLE_eq_some_decodeRawEhdr bs h hExt]
    rfl
  rw [hParse]
  unfold Decoder.decodePrefixByteArray
  simp only [elf64EhdrX86_64, Decoder.map?, elf64Ehdr, Decoder.total, h, ↓reduceDIte,
    Option.bind_some]
  cases hv : validateX86_64 (decodeRawEhdr (ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt)) <;>
    simp [eq_comm]

theorem elf64Ehdr_exactByteArray_toOption_of_size (bs : ByteArray) (h : bs.size = headerSize) :
    (elf64Ehdr.exactByteArray bs).toOption = parseLE bs := by
  have hLe : headerSize ≤ bs.size := by omega
  have hExt : (bs.extract 0 headerSize).size = headerSize := by
    simp [ByteArray.size_extract, h]
  rw [parseLE_eq_some_decodeRawEhdr bs hLe hExt]
  have hEqExt : bs.extract 0 headerSize = bs := by
    simpa [h] using (ByteArray.extract_zero_size (b := bs))
  have hVec : ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt =
      ByteVec.ofByteArray headerSize bs h := by
    congr 1
  rw [hVec]
  simp [Decoder.exactByteArray, Decoder.apply, elf64Ehdr, Decoder.total, h, Except.toOption]

theorem elf64EhdrX86_64_exactByteArray_toOption_of_size (bs : ByteArray) (h : bs.size = headerSize) :
    (elf64EhdrX86_64.exactByteArray bs).toOption = parseStrict bs := by
  have hLe : headerSize ≤ bs.size := by omega
  have hExt : (bs.extract 0 headerSize).size = headerSize := by
    simp [ByteArray.size_extract, h]
  have hEqExt : bs.extract 0 headerSize = bs := by
    simpa [h] using (ByteArray.extract_zero_size (b := bs))
  have hVec : ByteVec.ofByteArray headerSize (bs.extract 0 headerSize) hExt =
      ByteVec.ofByteArray headerSize bs h := by
    congr 1
  have hParse : parseStrict bs =
      validateX86_64 (decodeRawEhdr (ByteVec.ofByteArray headerSize bs h)) := by
    change (parseLE bs).bind validateX86_64 = _
    rw [parseLE_eq_some_decodeRawEhdr bs hLe hExt, hVec]
    rfl
  rw [hParse]
  unfold Decoder.exactByteArray Decoder.apply
  simp only [elf64EhdrX86_64, Decoder.map?, elf64Ehdr, Decoder.total, h, ↓reduceDIte,
    Option.bind_some]
  cases validateX86_64 (decodeRawEhdr (ByteVec.ofByteArray headerSize bs h)) <;>
    simp [Except.toOption]

theorem elf64Ehdr_exactByteArray_tooLong_while_parseLE_isSome (bs : ByteArray)
    (h : headerSize < bs.size) :
    elf64Ehdr.exactByteArray bs = .error (.tooLong bs.size headerSize) ∧
      (parseLE bs).isSome = true := by
  constructor
  · exact Decoder.exactByteArray_error_tooLong elf64Ehdr h
  · have hLe : headerSize ≤ bs.size := by omega
    have hExt : (bs.extract 0 headerSize).size = headerSize := by
      simp [ByteArray.size_extract, Nat.min_eq_left hLe]
    rw [parseLE_eq_some_decodeRawEhdr bs hLe hExt]
    rfl

theorem validateX86_64_eq_some_iff (h : RawEhdr) (v : X86_64Ehdr) :
    validateX86_64 h = some v ↔ StrictX86_64Profile h ∧ v.1.1.1.1 = h := by
  unfold validateX86_64 StrictX86_64Profile LinuxGnuMachineProfile
  by_cases p : HasMagic h
  · by_cases q : HasClassDataVersion h
    · by_cases r : HasLinuxAbi h
      · by_cases s : IsX86_64 h
        · simp only [p, q, r, s, ↓reduceDIte, Option.some.injEq, true_and]
          constructor
          · intro hv; subst hv; exact ⟨s, rfl⟩
          · rintro ⟨_, hv⟩
            rcases v with ⟨⟨⟨⟨raw, p'⟩, q'⟩, r'⟩, s'⟩
            dsimp at hv
            subst hv
            rfl
        · simp only [p, q, r, s, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
          intro hProf
          exact absurd hProf.2.2.2 s
      · simp [p, q, r]
    · simp [p, q]
  · simp [p]

theorem validateX86_64_isSome_iff (h : RawEhdr) :
    (validateX86_64 h).isSome = true ↔ StrictX86_64Profile h := by
  cases hv : validateX86_64 h with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hProf
    rcases hProf with ⟨p, q, r, s⟩
    have hSome : validateX86_64 h = some ⟨⟨⟨⟨h, p⟩, q⟩, r⟩, s⟩ := by
      simp [validateX86_64, p, q, r, IsX86_64, s]
    rw [hv] at hSome
    cases hSome
  | some v =>
    simp only [Option.isSome_some, true_iff]
    exact ((validateX86_64_eq_some_iff h v).mp hv).1

theorem elf64EhdrX86_64_decode_eq_some_iff (bytes : ByteVec headerSize) (v : X86_64Ehdr) :
    elf64EhdrX86_64.decode bytes = some v ↔ elf64Ehdr.decode bytes = some v.1.1.1.1 := by
  change validateX86_64 (decodeRawEhdr bytes) = some v ↔ some (decodeRawEhdr bytes) = some v.1.1.1.1
  rw [validateX86_64_eq_some_iff, Option.some.injEq]
  constructor
  · intro ⟨_, hEq⟩; exact hEq.symm
  · intro hEq
    refine ⟨?_, hEq.symm⟩
    rw [hEq]
    exact ⟨v.1.1.1.2, v.1.1.2, v.1.2, v.2⟩

theorem elf64EhdrX86_64_apply_invalid_of_not_profile {bytes : ByteVec headerSize}
    (hNot : ¬ StrictX86_64Profile (decodeRawEhdr bytes)) :
    elf64EhdrX86_64.apply bytes = .error .invalid := by
  unfold Decoder.apply elf64EhdrX86_64 Decoder.map? elf64Ehdr Decoder.total
  simp only [Option.bind_some]
  cases hv : validateX86_64 (decodeRawEhdr bytes) with
  | none => rfl
  | some v =>
    exact absurd ((validateX86_64_eq_some_iff _ v).mp hv).1 hNot

theorem elf64EhdrX86_64_compatible_with_linuxGnu (bytes : ByteVec headerSize) :
    (elf64EhdrX86_64.decode bytes).map (fun v => v.1.1.1.1) =
      ((elf64EhdrLinuxGnu EM_X86_64).decode bytes).map Subtype.val := by
  unfold elf64EhdrX86_64 elf64EhdrLinuxGnu Decoder.refine Decoder.map? elf64Ehdr Decoder.total
  simp only [Option.bind_some]
  by_cases hProf : StrictX86_64Profile (decodeRawEhdr bytes)
  · rcases hProf with ⟨p, q, r, s⟩
    have hVal : validateX86_64 (decodeRawEhdr bytes) =
        some ⟨⟨⟨⟨decodeRawEhdr bytes, p⟩, q⟩, r⟩, s⟩ := by
      simp [validateX86_64, p, q, r, IsX86_64, s]
    have hProf' : LinuxGnuMachineProfile EM_X86_64 (decodeRawEhdr bytes) := ⟨p, q, r, s⟩
    simp [hVal, hProf']
  · have hNone : validateX86_64 (decodeRawEhdr bytes) = none := by
      cases hv : validateX86_64 (decodeRawEhdr bytes) with
      | none => rfl
      | some v => exact absurd ((validateX86_64_eq_some_iff _ v).mp hv).1 hProf
    have hNot' : ¬ LinuxGnuMachineProfile EM_X86_64 (decodeRawEhdr bytes) := hProf
    simp [hNone, hNot']

end Silmaril.Proofs.Elf.CAbi.Adapters
