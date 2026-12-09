module

public import Silmaril.Formats.Sqlite.Jsonb.Defs
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Header

/-! # Proofs for SQLite JSONB recursive encode/decode round-trips and validity levels -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Proofs.Formats.Sqlite.Jsonb.Header

theorem encodeList_length_pos (n : Node) : 1 ≤ n.encodeList.length := by
  cases n with
  | null => simp [Node.encodeList]
  | bool b => cases b <;> simp [Node.encodeList]
  | int p | int5 p | float p | float5 p | text _ p =>
    simp [Node.encodeList, header_encodeList_length]
    have := (sizeForm_headerLen_bounds (SizeForm.canonical p.length)).1
    simp [Header.headerLen, Header.canonical]; omega
  | array items =>
    simp [Node.encodeList, header_encodeList_length]
    have := (sizeForm_headerLen_bounds (SizeForm.canonical (Node.encodeArrayItems items).length)).1
    simp [Header.headerLen, Header.canonical]; omega
  | object members =>
    simp [Node.encodeList, header_encodeList_length]
    have := (sizeForm_headerLen_bounds (SizeForm.canonical (Node.encodeObjectMembers members).length)).1
    simp [Header.headerLen, Header.canonical]; omega

theorem canonical_isCanonical (tag : Tag) (sz : Nat) :
    (Header.canonical tag sz).isCanonical = true := by
  simp [Header.canonical, Header.isCanonical, SizeForm.isCanonical]

theorem canonical_headerLen_mono {a b : Nat} (h : a ≤ b) :
    (SizeForm.canonical a).headerLen ≤ (SizeForm.canonical b).headerLen := by
  unfold SizeForm.canonical
  split_ifs <;> simp [SizeForm.headerLen, SizeForm.extraBytes] <;> omega

private theorem header_canonical_null :
    (Header.canonical .null 0).encodeList = [0x00] := rfl
private theorem header_canonical_true :
    (Header.canonical .true 0).encodeList = [0x01] := rfl
private theorem header_canonical_false :
    (Header.canonical .false 0).encodeList = [0x02] := rfl

private theorem decodePrefix_atomic_null (off : Nat) (rest : List UInt8) :
    Header.decodePrefix off (0x00 :: rest) = .ok (Header.canonical .null 0, rest) := by
  simpa [header_canonical_null] using
    header_decodePrefix_canonical .null (size := 0) (by decide) off rest

private theorem decodePrefix_atomic_true (off : Nat) (rest : List UInt8) :
    Header.decodePrefix off (0x01 :: rest) = .ok (Header.canonical .true 0, rest) := by
  simpa [header_canonical_true] using
    header_decodePrefix_canonical .true (size := 0) (by decide) off rest

private theorem decodePrefix_atomic_false (off : Nat) (rest : List UInt8) :
    Header.decodePrefix off (0x02 :: rest) = .ok (Header.canonical .false 0, rest) := by
  simpa [header_canonical_false] using
    header_decodePrefix_canonical .false (size := 0) (by decide) off rest

/-! ## Encode → Decode round-trip (both strict and canonical) -/

private theorem decodeOneAux_canonical_step
    (reqCanon : Bool) (depthLimit f depth off : Nat) (tag : Tag)
    (payload rest : List UInt8)
    (hnd : ¬ depth > depthLimit) (hlen : payload.length < 2 ^ 32) :
    let hdr := Header.canonical tag payload.length
    decodeOneAux reqCanon depthLimit (f + 1) depth off (hdr.encodeList ++ (payload ++ rest)) =
      match tag with
      | .null =>
        if hdr.headerLen + payload.length == 1 then .ok (.null, rest, off + hdr.headerLen + payload.length)
        else .error (.invalidAtomicHeader .null hdr.headerLen payload.length off)
      | .true =>
        if hdr.headerLen + payload.length == 1 then .ok (.bool true, rest, off + hdr.headerLen + payload.length)
        else .error (.invalidAtomicHeader .true hdr.headerLen payload.length off)
      | .false =>
        if hdr.headerLen + payload.length == 1 then .ok (.bool false, rest, off + hdr.headerLen + payload.length)
        else .error (.invalidAtomicHeader .false hdr.headerLen payload.length off)
      | .int =>
        if validIntPayload payload then .ok (.int (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
        else .error (.invalidPayload .int off)
      | .int5 =>
        if validInt5Payload payload then .ok (.int5 (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
        else .error (.invalidPayload .int5 off)
      | .float =>
        if validFloatPayload true payload then .ok (.float (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
        else .error (.invalidPayload .float off)
      | .float5 =>
        if validFloatPayload false payload then .ok (.float5 (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
        else .error (.invalidPayload .float5 off)
      | .text =>
        if validTextPayload payload then .ok (.text .text (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
        else .error (.invalidPayload .text off)
      | .textJ =>
        if validTextJPayload payload then .ok (.text .textJ (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
        else .error (.invalidPayload .textJ off)
      | .text5 =>
        if validText5Payload payload then .ok (.text .text5 (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
        else .error (.invalidPayload .text5 off)
      | .textRaw =>
        .ok (.text .textRaw (Bytes.ofList payload), rest, off + hdr.headerLen + payload.length)
      | .array =>
        match decodeArrayAux reqCanon depthLimit f (depth + 1) (off + hdr.headerLen) payload with
        | .ok items => .ok (.array items, rest, off + hdr.headerLen + payload.length)
        | .error e => .error e
      | .object =>
        match decodeObjectAux reqCanon depthLimit f (depth + 1) (off + hdr.headerLen) payload with
        | .ok members => .ok (.object members, rest, off + hdr.headerLen + payload.length)
        | .error e => .error e := by
  intro hdr
  unfold decodeOneAux
  simp only [hnd, ↓reduceIte]
  rw [header_decodePrefix_canonical tag hlen off (payload ++ rest)]
  dsimp only
  have hcan : (reqCanon && !hdr.isCanonical) = false := by
    simp [hdr, canonical_isCanonical]
  rw [hcan]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hle : ¬ (payload ++ rest).length < payload.length := by simp
  simp only [hdr, Header.canonical, hle, ↓reduceIte]
  have htake : (payload ++ rest).take payload.length = payload := List.take_left
  have hdrop : (payload ++ rest).drop payload.length = rest := List.drop_left
  simp only [htake, hdrop]
  rfl

mutual
  theorem decodeOneAux_encodeList (n : Node) (reqCanon : Bool)
      (depth depthLimit off fuel : Nat) (rest : List UInt8)
      (hwf : n.WellFormedAt depth depthLimit)
      (hfuel : 2 * n.encodeList.length ≤ fuel) :
      decodeOneAux reqCanon depthLimit fuel depth off (n.encodeList ++ rest) =
        .ok (n, rest, off + n.encodeList.length) := by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := by
      have := encodeList_length_pos n
      exact ⟨fuel - 1, by omega⟩
    cases n with
    | null =>
      have hd : ¬ depth > depthLimit := by
        simp [Node.WellFormedAt] at hwf; omega
      simp [Node.encodeList, decodeOneAux, hd, decodePrefix_atomic_null,
            Header.canonical, Header.isCanonical, SizeForm.isCanonical,
            Header.headerLen, SizeForm.canonical, SizeForm.headerLen, SizeForm.extraBytes]
    | bool b =>
      have hd : ¬ depth > depthLimit := by
        simp [Node.WellFormedAt] at hwf; omega
      cases b
      · simp [Node.encodeList, decodeOneAux, hd, decodePrefix_atomic_false,
              Header.canonical, Header.isCanonical, SizeForm.isCanonical,
              Header.headerLen, SizeForm.canonical, SizeForm.headerLen, SizeForm.extraBytes]
      · simp [Node.encodeList, decodeOneAux, hd, decodePrefix_atomic_true,
              Header.canonical, Header.isCanonical, SizeForm.isCanonical,
              Header.headerLen, SizeForm.canonical, SizeForm.headerLen, SizeForm.extraBytes]
    | int p =>
      rcases hwf with ⟨hd, hval, hlen⟩
      have hstep := decodeOneAux_canonical_step reqCanon depthLimit f depth off .int p.toList rest
        (by omega) (by simpa [Bytes.length_toList] using hlen)
      rw [Node.encodeList, List.append_assoc]
      simp only [Bytes.length_toList] at hstep ⊢
      rw [hstep, Bytes.ofList_toList, List.length_append, header_encodeList_length,
          Bytes.length_toList, Nat.add_assoc]
      simp only [hval, ↓reduceIte]
    | int5 p =>
      rcases hwf with ⟨hd, hval, hlen⟩
      have hstep := decodeOneAux_canonical_step reqCanon depthLimit f depth off .int5 p.toList rest
        (by omega) (by simpa [Bytes.length_toList] using hlen)
      rw [Node.encodeList, List.append_assoc]
      simp only [Bytes.length_toList] at hstep ⊢
      rw [hstep, Bytes.ofList_toList, List.length_append, header_encodeList_length,
          Bytes.length_toList, Nat.add_assoc]
      simp only [hval, ↓reduceIte]
    | float p =>
      rcases hwf with ⟨hd, hval, hlen⟩
      have hstep := decodeOneAux_canonical_step reqCanon depthLimit f depth off .float p.toList rest
        (by omega) (by simpa [Bytes.length_toList] using hlen)
      rw [Node.encodeList, List.append_assoc]
      simp only [Bytes.length_toList] at hstep ⊢
      rw [hstep, Bytes.ofList_toList, List.length_append, header_encodeList_length,
          Bytes.length_toList, Nat.add_assoc]
      simp only [hval, ↓reduceIte]
    | float5 p =>
      rcases hwf with ⟨hd, hval, hlen⟩
      have hstep := decodeOneAux_canonical_step reqCanon depthLimit f depth off .float5 p.toList rest
        (by omega) (by simpa [Bytes.length_toList] using hlen)
      rw [Node.encodeList, List.append_assoc]
      simp only [Bytes.length_toList] at hstep ⊢
      rw [hstep, Bytes.ofList_toList, List.length_append, header_encodeList_length,
          Bytes.length_toList, Nat.add_assoc]
      simp only [hval, ↓reduceIte]
    | text kind p =>
      rcases hwf with ⟨hd, hval, hlen⟩
      have hstep := decodeOneAux_canonical_step reqCanon depthLimit f depth off kind.toTag p.toList rest
        (by omega) (by simpa [Bytes.length_toList] using hlen)
      rw [Node.encodeList, List.append_assoc]
      simp only [Bytes.length_toList] at hstep ⊢
      rw [hstep]
      cases kind with
      | text =>
        simp only [TextKind.toTag, validScalarPayload] at hval ⊢
        simp only [hval, ↓reduceIte, Bytes.ofList_toList, List.length_append,
                   header_encodeList_length, Bytes.length_toList, Nat.add_assoc]
      | textJ =>
        simp only [TextKind.toTag, validScalarPayload] at hval ⊢
        simp only [hval, ↓reduceIte, Bytes.ofList_toList, List.length_append,
                   header_encodeList_length, Bytes.length_toList, Nat.add_assoc]
      | text5 =>
        simp only [TextKind.toTag, validScalarPayload] at hval ⊢
        simp only [hval, ↓reduceIte, Bytes.ofList_toList, List.length_append,
                   header_encodeList_length, Bytes.length_toList, Nat.add_assoc]
      | textRaw =>
        simp only [TextKind.toTag, Bytes.ofList_toList, List.length_append,
                   header_encodeList_length, Bytes.length_toList, Nat.add_assoc]
    | array items =>
      rcases hwf with ⟨hd, hlen, hitems⟩
      let payload := Node.encodeArrayItems items
      have hhdr_pos : 1 ≤ (Header.canonical .array payload.length).headerLen :=
        (sizeForm_headerLen_bounds (SizeForm.canonical payload.length)).1
      have hfuel_sub : 2 * payload.length + 1 ≤ f := by
        simp only [Node.encodeList, List.length_append, header_encodeList_length] at hfuel
        change 2 * ((Header.canonical .array payload.length).headerLen + payload.length) ≤ f + 1 at hfuel
        omega
      have ih := decodeArrayAux_encodeArrayItems items reqCanon (depth + 1) depthLimit
        (off + (Header.canonical .array payload.length).headerLen) f hitems hfuel_sub
      have hstep := decodeOneAux_canonical_step reqCanon depthLimit f depth off .array payload rest
        (by omega) hlen
      rw [Node.encodeList, List.append_assoc]
      change decodeOneAux reqCanon depthLimit (f + 1) depth off
        ((Header.canonical .array payload.length).encodeList ++ (payload ++ rest)) = _
      rw [hstep]
      dsimp only
      rw [ih]
      simp only [List.length_append, header_encodeList_length, Nat.add_assoc]
      rfl
    | object members =>
      rcases hwf with ⟨hd, hlen, hmembers⟩
      let payload := Node.encodeObjectMembers members
      have hhdr_pos : 1 ≤ (Header.canonical .object payload.length).headerLen :=
        (sizeForm_headerLen_bounds (SizeForm.canonical payload.length)).1
      have hfuel_sub : 2 * payload.length + 1 ≤ f := by
        simp only [Node.encodeList, List.length_append, header_encodeList_length] at hfuel
        change 2 * ((Header.canonical .object payload.length).headerLen + payload.length) ≤ f + 1 at hfuel
        omega
      have ih := decodeObjectAux_encodeObjectMembers members reqCanon (depth + 1) depthLimit
        (off + (Header.canonical .object payload.length).headerLen) f hmembers hfuel_sub
      have hstep := decodeOneAux_canonical_step reqCanon depthLimit f depth off .object payload rest
        (by omega) hlen
      rw [Node.encodeList, List.append_assoc]
      change decodeOneAux reqCanon depthLimit (f + 1) depth off
        ((Header.canonical .object payload.length).encodeList ++ (payload ++ rest)) = _
      rw [hstep]
      dsimp only
      rw [ih]
      simp only [List.length_append, header_encodeList_length, Nat.add_assoc]
      rfl

  theorem decodeArrayAux_encodeArrayItems (items : List Node) (reqCanon : Bool)
      (depth depthLimit off fuel : Nat)
      (hwf : Node.WellFormedListAt depth depthLimit items)
      (hfuel : 2 * (Node.encodeArrayItems items).length + 1 ≤ fuel) :
      decodeArrayAux reqCanon depthLimit fuel depth off (Node.encodeArrayItems items) =
        .ok items := by
    cases items with
    | nil => simp [Node.encodeArrayItems, decodeArrayAux]
    | cons x xs =>
      rcases hwf with ⟨hx, hxs⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hx_pos := encodeList_length_pos x
      have hlen_split : (Node.encodeArrayItems (x :: xs)).length =
          x.encodeList.length + (Node.encodeArrayItems xs).length := by
        simp [Node.encodeArrayItems]
      have hfuel_x : 2 * x.encodeList.length ≤ f := by omega
      have hfuel_xs : 2 * (Node.encodeArrayItems xs).length + 1 ≤ f := by omega
      have ih_x := decodeOneAux_encodeList x reqCanon depth depthLimit off f
        (Node.encodeArrayItems xs) hx hfuel_x
      have ih_xs := decodeArrayAux_encodeArrayItems xs reqCanon depth depthLimit
        (off + x.encodeList.length) f hxs hfuel_xs
      have hne : x.encodeList ++ Node.encodeArrayItems xs ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_nil] at hlen
        omega
      cases hbytes : x.encodeList ++ Node.encodeArrayItems xs with
      | nil => exact absurd hbytes hne
      | cons b bs =>
        simp only [Node.encodeArrayItems, hbytes, decodeArrayAux]
        rw [← hbytes, ih_x]
        simp only []
        rw [ih_xs]

  theorem decodeObjectAux_encodeObjectMembers (members : List (Key × Node)) (reqCanon : Bool)
      (depth depthLimit off fuel : Nat)
      (hwf : Node.WellFormedMembersAt depth depthLimit members)
      (hfuel : 2 * (Node.encodeObjectMembers members).length + 1 ≤ fuel) :
      decodeObjectAux reqCanon depthLimit fuel depth off (Node.encodeObjectMembers members) =
        .ok members := by
    cases members with
    | nil => simp [Node.encodeObjectMembers, decodeObjectAux]
    | cons kv xs =>
      rcases kv with ⟨k, v⟩
      rcases hwf with ⟨hd, hk_val, hk_len, hv, hxs⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      let keyNode : Node := .text k.kind k.payload
      have hk_wf : keyNode.WellFormedAt depth depthLimit := ⟨hd, hk_val, hk_len⟩
      have hk_pos := encodeList_length_pos keyNode
      have hv_pos := encodeList_length_pos v
      have hbytes_eq : Node.encodeObjectMembers ((k, v) :: xs) =
          keyNode.encodeList ++ (v.encodeList ++ Node.encodeObjectMembers xs) := by
        simp [Node.encodeObjectMembers, keyNode, Node.encodeList, List.append_assoc]
      rw [hbytes_eq] at hfuel ⊢
      have hlen_split : (keyNode.encodeList ++ (v.encodeList ++ Node.encodeObjectMembers xs)).length =
          keyNode.encodeList.length + v.encodeList.length + (Node.encodeObjectMembers xs).length := by
        simp [List.length_append, Nat.add_assoc]
      have hfuel_k : 2 * keyNode.encodeList.length ≤ f := by omega
      have hfuel_v : 2 * v.encodeList.length ≤ f := by omega
      have hfuel_xs : 2 * (Node.encodeObjectMembers xs).length + 1 ≤ f := by omega
      have ih_k := decodeOneAux_encodeList keyNode reqCanon depth depthLimit off f
        (v.encodeList ++ Node.encodeObjectMembers xs) hk_wf hfuel_k
      have ih_v := decodeOneAux_encodeList v reqCanon depth depthLimit
        (off + keyNode.encodeList.length) f (Node.encodeObjectMembers xs) hv hfuel_v
      have ih_xs := decodeObjectAux_encodeObjectMembers xs reqCanon depth depthLimit
        (off + keyNode.encodeList.length + v.encodeList.length) f hxs hfuel_xs
      have hne1 : keyNode.encodeList ++ (v.encodeList ++ Node.encodeObjectMembers xs) ≠ [] := by
        intro h; have hlen := congrArg List.length h
        simp only [List.length_append, List.length_nil] at hlen; omega
      have hne2 : v.encodeList ++ Node.encodeObjectMembers xs ≠ [] := by
        intro h; have hlen := congrArg List.length h
        simp only [List.length_append, List.length_nil] at hlen; omega
      cases h1 : keyNode.encodeList ++ (v.encodeList ++ Node.encodeObjectMembers xs) with
      | nil => exact absurd h1 hne1
      | cons b1 bs1 =>
        simp only [decodeObjectAux]
        rw [← h1, ih_k]
        dsimp only [keyNode]
        cases h2 : v.encodeList ++ Node.encodeObjectMembers xs with
        | nil => exact absurd h2 hne2
        | cons b2 bs2 =>
          simp only []
          rw [← h2, ih_v]
          simp only []
          rw [ih_xs]
end

theorem decodeWith_encode (reqCanon : Bool) (depthLimit : Nat) {n : Node}
    (hwf : n.WellFormed depthLimit) :
    decodeWith reqCanon depthLimit (encode n) = .ok n := by
  unfold decodeWith encode Node.encode
  simp only [Bytes.toList_ofList]
  have h := decodeOneAux_encodeList n reqCanon 1 depthLimit 0 (2 * n.encodeList.length + 1) []
    hwf (by omega)
  simp only [List.append_nil] at h
  rw [h]
  rfl

/-! ## Decode → Well-formedness and Canonical Byte-Level Round-Trip -/

private theorem atomic_header_canonical {h : Header}
    (hfit : h.sizeForm.fits h.payloadSize = true)
    (h1 : h.headerLen + h.payloadSize = 1) :
    h.payloadSize = 0 ∧ h.sizeForm = .inline 0 := by
  have hhdr_pos := (sizeForm_headerLen_bounds h.sizeForm).1
  have hsz0 : h.payloadSize = 0 := by
    simp only [Header.headerLen] at h1; omega
  have hhdr1 : h.sizeForm.headerLen = 1 := by
    simp only [Header.headerLen] at h1; omega
  have hform0 : h.sizeForm = .inline 0 := by
    have huniq := sizeForm_canonical_unique_len hfit
    rw [hsz0] at huniq
    exact huniq (by simpa [SizeForm.canonical, SizeForm.headerLen, SizeForm.extraBytes] using hhdr1)
  exact ⟨hsz0, hform0⟩

private theorem scalar_decode_bounds {h : Header} {bs afterHeader : List UInt8}
    (hbs_eq : bs = h.encodeList ++ afterHeader)
    (hhdr_min : (SizeForm.canonical h.payloadSize).headerLen ≤ h.headerLen)
    (hafter_ge : h.payloadSize ≤ afterHeader.length) :
    (Header.canonical h.tag h.payloadSize).headerLen + h.payloadSize +
      (afterHeader.drop h.payloadSize).length ≤ bs.length := by
  have hbs_len : bs.length = h.headerLen + afterHeader.length := by
    rw [hbs_eq, List.length_append, header_encodeList_length]
  have hsplit : (afterHeader.take h.payloadSize).length + (afterHeader.drop h.payloadSize).length =
      afterHeader.length := by
    rw [← List.length_append, List.take_append_drop]
  have htake : (afterHeader.take h.payloadSize).length = h.payloadSize :=
    List.length_take_of_le hafter_ge
  simp only [Header.canonical, Header.headerLen] at hhdr_min hbs_len ⊢
  omega

private theorem canonical_scalar_bytes {bs afterHeader : List UInt8} {h : Header} {tag : Tag}
    (hbs_eq : bs = h.encodeList ++ afterHeader)
    (hch : h = Header.canonical h.tag h.payloadSize)
    (htag : h.tag = tag)
    (hpay_len : (afterHeader.take h.payloadSize).length = h.payloadSize) :
    bs = ((Header.canonical tag (Bytes.ofList (afterHeader.take h.payloadSize)).length).encodeList ++
          (Bytes.ofList (afterHeader.take h.payloadSize)).toList) ++
          afterHeader.drop h.payloadSize := by
  simp only [Bytes.length_ofList, Bytes.toList_ofList, hpay_len, List.append_assoc,
             List.take_append_drop]
  rw [hbs_eq, hch, htag]
  rfl

private theorem canonical_container_bytes {bs afterHeader payload : List UInt8} {h : Header} {tag : Tag}
    (hbs_eq : bs = h.encodeList ++ afterHeader)
    (hch : h = Header.canonical h.tag h.payloadSize)
    (htag : h.tag = tag)
    (hpay_eq : afterHeader.take h.payloadSize = payload)
    (hsz_eq : h.payloadSize = payload.length) :
    bs = ((Header.canonical tag payload.length).encodeList ++ payload) ++
          afterHeader.drop h.payloadSize := by
  rw [List.append_assoc, hbs_eq, hch, htag]
  simp only [Header.canonical]
  rw [hsz_eq]
  congr 1
  rw [← hsz_eq, ← hpay_eq, List.take_append_drop]

private theorem decodeOneAux_wellFormed_and_canonical :
    ∀ (fuel : Nat),
      (∀ (reqCanon : Bool) (depthLimit depth off : Nat) (bs rest : List UInt8)
         (n : Node) (nextOff : Nat),
        decodeOneAux reqCanon depthLimit fuel depth off bs = .ok (n, rest, nextOff) →
        n.WellFormedAt depth depthLimit ∧
        n.encodeList.length + rest.length ≤ bs.length ∧
        (reqCanon = true → bs = n.encodeList ++ rest)) ∧
      (∀ (reqCanon : Bool) (depthLimit depth off : Nat) (bs : List UInt8)
         (items : List Node),
        decodeArrayAux reqCanon depthLimit fuel depth off bs = .ok items →
        Node.WellFormedListAt depth depthLimit items ∧
        (Node.encodeArrayItems items).length ≤ bs.length ∧
        (reqCanon = true → bs = Node.encodeArrayItems items)) ∧
      (∀ (reqCanon : Bool) (depthLimit depth off : Nat) (bs : List UInt8)
         (members : List (Key × Node)),
        decodeObjectAux reqCanon depthLimit fuel depth off bs = .ok members →
        Node.WellFormedMembersAt depth depthLimit members ∧
        (Node.encodeObjectMembers members).length ≤ bs.length ∧
        (reqCanon = true → bs = Node.encodeObjectMembers members)) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ hd; simp [decodeOneAux] at hd
    · intro _ _ _ _ bs items hd
      cases bs with
      | nil =>
        simp only [decodeArrayAux, Except.ok.injEq] at hd
        subst hd
        exact ⟨trivial, by simp [Node.encodeArrayItems], fun _ => rfl⟩
      | cons _ _ => simp [decodeArrayAux] at hd
    · intro _ _ _ _ bs members hd
      cases bs with
      | nil =>
        simp only [decodeObjectAux, Except.ok.injEq] at hd
        subst hd
        exact ⟨trivial, by simp [Node.encodeObjectMembers], fun _ => rfl⟩
      | cons _ _ => simp [decodeObjectAux] at hd
  | succ f ih =>
    rcases ih with ⟨ihOne, ihArr, ihObj⟩
    refine ⟨?_, ?_, ?_⟩
    · -- decodeOneAux
      intro reqCanon depthLimit depth off bs rest n nextOff hd
      simp only [decodeOneAux] at hd
      split at hd
      · cases hd
      · rename_i hdepth
        have hdle : depth ≤ depthLimit := Nat.le_of_not_lt hdepth
        cases hpre : Header.decodePrefix off bs with
        | error e => rw [hpre] at hd; cases hd
        | ok pair =>
          rcases pair with ⟨h, afterHeader⟩
          rw [hpre] at hd
          dsimp only at hd
          have hbs_eq := header_encodeList_decodePrefix hpre
          have hfit := header_decodePrefix_fitsSqlite3541 hpre
          have hsz_lt : h.payloadSize < 2 ^ 32 := by
            cases hf : h.sizeForm <;>
              simp [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, hf] at hfit <;> omega
          have hfit_decl : h.sizeForm.fits h.payloadSize = true := by
            cases hf : h.sizeForm <;>
              simp [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, SizeForm.fits, hf] at hfit ⊢ <;>
              omega
          have hhdr_min : (SizeForm.canonical h.payloadSize).headerLen ≤ h.headerLen :=
            sizeForm_canonical_minimal hfit_decl
          have hbs_len : bs.length = h.headerLen + afterHeader.length := by
            rw [hbs_eq, List.length_append, header_encodeList_length]
          split at hd
          · cases hd
          · rename_i hcanon_guard
            split at hd
            · cases hd
            · rename_i hlen_guard
              have hafter_ge : h.payloadSize ≤ afterHeader.length := Nat.le_of_not_lt hlen_guard
              have hpay_len : (afterHeader.take h.payloadSize).length = h.payloadSize :=
                List.length_take_of_le hafter_ge
              have hscalar_le := scalar_decode_bounds hbs_eq hhdr_min hafter_ge
              have hcanon_eq : reqCanon = true → h = Header.canonical h.tag h.payloadSize := by
                intro hr
                subst hr
                simp only [Bool.true_and, Bool.not_eq_true'] at hcanon_guard
                have hc : h.isCanonical = true := by
                  cases hcc : h.isCanonical <;> simp_all
                simp only [Header.isCanonical, SizeForm.isCanonical, decide_eq_true_eq] at hc
                cases h; simp only [Header.canonical]; congr
              cases htag : h.tag <;> rw [htag] at hd <;> dsimp only at hd
              · -- null
                split at hd
                · rename_i h1
                  obtain ⟨hsz0, hform0⟩ := atomic_header_canonical hfit_decl (beq_iff_eq.mp h1)
                  cases hd
                  refine ⟨hdle, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_cons, List.length_nil, hsz0, List.drop_zero]
                    have := (sizeForm_headerLen_bounds h.sizeForm).1
                    simp only [Header.headerLen] at hbs_len; omega
                  · intro _
                    have hheq : h = Header.canonical .null 0 := by
                      cases h; simp only [Header.canonical, SizeForm.canonical]
                      simp only [] at htag hform0 hsz0; subst htag; subst hform0; subst hsz0; rfl
                    rw [hbs_eq, hheq, header_canonical_null]
                    rfl
                · cases hd
              · -- true
                split at hd
                · rename_i h1
                  obtain ⟨hsz0, hform0⟩ := atomic_header_canonical hfit_decl (beq_iff_eq.mp h1)
                  cases hd
                  refine ⟨hdle, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_cons, List.length_nil, hsz0, List.drop_zero]
                    have := (sizeForm_headerLen_bounds h.sizeForm).1
                    simp only [Header.headerLen] at hbs_len; omega
                  · intro _
                    have hheq : h = Header.canonical .true 0 := by
                      cases h; simp only [Header.canonical, SizeForm.canonical]
                      simp only [] at htag hform0 hsz0; subst htag; subst hform0; subst hsz0; rfl
                    rw [hbs_eq, hheq, header_canonical_true]
                    rfl
                · cases hd
              · -- false
                split at hd
                · rename_i h1
                  obtain ⟨hsz0, hform0⟩ := atomic_header_canonical hfit_decl (beq_iff_eq.mp h1)
                  cases hd
                  refine ⟨hdle, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_cons, List.length_nil, hsz0, List.drop_zero]
                    have := (sizeForm_headerLen_bounds h.sizeForm).1
                    simp only [Header.headerLen] at hbs_len; omega
                  · intro _
                    have hheq : h = Header.canonical .false 0 := by
                      cases h; simp only [Header.canonical, SizeForm.canonical]
                      simp only [] at htag hform0 hsz0; subst htag; subst hform0; subst hsz0; rfl
                    rw [hbs_eq, hheq, header_canonical_false]
                    rfl
                · cases hd
              · -- int
                split at hd
                · rename_i hval
                  cases hd
                  refine ⟨⟨hdle, by simpa using hval, by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_append, header_encodeList_length,
                               Bytes.length_ofList, Bytes.toList_ofList, hpay_len]
                    simpa [htag] using hscalar_le
                  · intro hr
                    exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
                · cases hd
              · -- int5
                split at hd
                · rename_i hval
                  cases hd
                  refine ⟨⟨hdle, by simpa using hval, by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_append, header_encodeList_length,
                               Bytes.length_ofList, Bytes.toList_ofList, hpay_len]
                    simpa [htag] using hscalar_le
                  · intro hr
                    exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
                · cases hd
              · -- float
                split at hd
                · rename_i hval
                  cases hd
                  refine ⟨⟨hdle, by simpa using hval, by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_append, header_encodeList_length,
                               Bytes.length_ofList, Bytes.toList_ofList, hpay_len]
                    simpa [htag] using hscalar_le
                  · intro hr
                    exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
                · cases hd
              · -- float5
                split at hd
                · rename_i hval
                  cases hd
                  refine ⟨⟨hdle, by simpa using hval, by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_append, header_encodeList_length,
                               Bytes.length_ofList, Bytes.toList_ofList, hpay_len]
                    simpa [htag] using hscalar_le
                  · intro hr
                    exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
                · cases hd
              · -- text
                split at hd
                · rename_i hval
                  cases hd
                  refine ⟨⟨hdle, by simpa [validScalarPayload, TextKind.toTag] using hval,
                           by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, TextKind.toTag, List.length_append,
                               header_encodeList_length, Bytes.length_ofList, Bytes.toList_ofList,
                               hpay_len]
                    simpa [htag] using hscalar_le
                  · intro hr
                    exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
                · cases hd
              · -- textJ
                split at hd
                · rename_i hval
                  cases hd
                  refine ⟨⟨hdle, by simpa [validScalarPayload, TextKind.toTag] using hval,
                           by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, TextKind.toTag, List.length_append,
                               header_encodeList_length, Bytes.length_ofList, Bytes.toList_ofList,
                               hpay_len]
                    simpa [htag] using hscalar_le
                  · intro hr
                    exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
                · cases hd
              · -- text5
                split at hd
                · rename_i hval
                  cases hd
                  refine ⟨⟨hdle, by simpa [validScalarPayload, TextKind.toTag] using hval,
                           by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, TextKind.toTag, List.length_append,
                               header_encodeList_length, Bytes.length_ofList, Bytes.toList_ofList,
                               hpay_len]
                    simpa [htag] using hscalar_le
                  · intro hr
                    exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
                · cases hd
              · -- textRaw
                cases hd
                refine ⟨⟨hdle, by simp [validScalarPayload, TextKind.toTag],
                         by simpa [Bytes.length_ofList, hpay_len]⟩, ?_, ?_⟩
                · simp only [Node.encodeList, TextKind.toTag, List.length_append,
                             header_encodeList_length, Bytes.length_ofList, Bytes.toList_ofList,
                             hpay_len]
                  simpa [htag] using hscalar_le
                · intro hr
                  exact canonical_scalar_bytes hbs_eq (hcanon_eq hr) htag hpay_len
              · -- array
                cases harr : decodeArrayAux reqCanon depthLimit f (depth + 1)
                    (off + h.headerLen) (afterHeader.take h.payloadSize) with
                | error e => rw [harr] at hd; cases hd
                | ok items =>
                  rw [harr] at hd
                  cases hd
                  obtain ⟨hwf_items, hitems_le, hitems_canon⟩ :=
                    ihArr reqCanon depthLimit (depth + 1) (off + h.headerLen)
                      (afterHeader.take h.payloadSize) items harr
                  have hitems_lt : (Node.encodeArrayItems items).length < 2 ^ 32 := by omega
                  have hhdr_le := canonical_headerLen_mono
                    (a := (Node.encodeArrayItems items).length) (b := h.payloadSize) (by omega)
                  refine ⟨⟨hdle, hitems_lt, hwf_items⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_append, header_encodeList_length,
                               Header.canonical, Header.headerLen]
                    simp only [Header.canonical, Header.headerLen] at hscalar_le
                    omega
                  · intro hr
                    have hpay_eq := hitems_canon hr
                    have hsz_eq : h.payloadSize = (Node.encodeArrayItems items).length := by
                      rw [← hpay_len, hpay_eq]
                    exact canonical_container_bytes hbs_eq (hcanon_eq hr) htag hpay_eq hsz_eq
              · -- object
                cases hobj : decodeObjectAux reqCanon depthLimit f (depth + 1)
                    (off + h.headerLen) (afterHeader.take h.payloadSize) with
                | error e => rw [hobj] at hd; cases hd
                | ok members =>
                  rw [hobj] at hd
                  cases hd
                  obtain ⟨hwf_members, hmembers_le, hmembers_canon⟩ :=
                    ihObj reqCanon depthLimit (depth + 1) (off + h.headerLen)
                      (afterHeader.take h.payloadSize) members hobj
                  have hmembers_lt : (Node.encodeObjectMembers members).length < 2 ^ 32 := by omega
                  have hhdr_le := canonical_headerLen_mono
                    (a := (Node.encodeObjectMembers members).length) (b := h.payloadSize) (by omega)
                  refine ⟨⟨hdle, hmembers_lt, hwf_members⟩, ?_, ?_⟩
                  · simp only [Node.encodeList, List.length_append, header_encodeList_length,
                               Header.canonical, Header.headerLen]
                    simp only [Header.canonical, Header.headerLen] at hscalar_le
                    omega
                  · intro hr
                    have hpay_eq := hmembers_canon hr
                    have hsz_eq : h.payloadSize = (Node.encodeObjectMembers members).length := by
                      rw [← hpay_len, hpay_eq]
                    exact canonical_container_bytes hbs_eq (hcanon_eq hr) htag hpay_eq hsz_eq
    · -- decodeArrayAux
      intro reqCanon depthLimit depth off bs items hd
      cases bs with
      | nil =>
        simp only [decodeArrayAux, Except.ok.injEq] at hd
        subst hd
        exact ⟨trivial, by simp [Node.encodeArrayItems], fun _ => rfl⟩
      | cons b bs' =>
        simp only [decodeArrayAux] at hd
        cases h1 : decodeOneAux reqCanon depthLimit f depth off (b :: bs') with
        | error e => rw [h1] at hd; cases hd
        | ok res1 =>
          rcases res1 with ⟨item, rest, nextOff⟩
          rw [h1] at hd; dsimp only at hd
          cases h2 : decodeArrayAux reqCanon depthLimit f depth nextOff rest with
          | error e => rw [h2] at hd; cases hd
          | ok tailItems =>
            rw [h2] at hd; cases hd
            obtain ⟨hwf1, hlen1, hcanon1⟩ := ihOne reqCanon depthLimit depth off (b :: bs') rest item nextOff h1
            obtain ⟨hwf2, hlen2, hcanon2⟩ := ihArr reqCanon depthLimit depth nextOff rest tailItems h2
            refine ⟨⟨hwf1, hwf2⟩, ?_, ?_⟩
            · simp only [Node.encodeArrayItems, List.length_append]; omega
            · intro hr
              rw [hcanon1 hr, hcanon2 hr]
              rfl
    · -- decodeObjectAux
      intro reqCanon depthLimit depth off bs members hd
      cases bs with
      | nil =>
        simp only [decodeObjectAux, Except.ok.injEq] at hd
        subst hd
        exact ⟨trivial, by simp [Node.encodeObjectMembers], fun _ => rfl⟩
      | cons b bs' =>
        simp only [decodeObjectAux] at hd
        cases hk : decodeOneAux reqCanon depthLimit f depth off (b :: bs') with
        | error e => rw [hk] at hd; cases hd
        | ok resk =>
          rcases resk with ⟨keyNode, afterKey, valOff⟩
          rw [hk] at hd; dsimp only at hd
          cases keyNode with
          | text kind keyPayload =>
            dsimp only at hd
            cases afterKey with
            | nil => cases hd
            | cons b2 bs2 =>
              dsimp only at hd
              cases hv : decodeOneAux reqCanon depthLimit f depth valOff (b2 :: bs2) with
              | error e => rw [hv] at hd; cases hd
              | ok resv =>
                rcases resv with ⟨valNode, rest, nextOff⟩
                rw [hv] at hd; dsimp only at hd
                cases htail : decodeObjectAux reqCanon depthLimit f depth nextOff rest with
                | error e => rw [htail] at hd; cases hd
                | ok tailMembers =>
                  rw [htail] at hd; cases hd
                  obtain ⟨hwfk, hlenk, hcanonk⟩ :=
                    ihOne reqCanon depthLimit depth off (b :: bs') (b2 :: bs2) (.text kind keyPayload) valOff hk
                  obtain ⟨hwfv, hlenv, hcanonv⟩ :=
                    ihOne reqCanon depthLimit depth valOff (b2 :: bs2) rest valNode nextOff hv
                  obtain ⟨hwft, hlent, hcanont⟩ :=
                    ihObj reqCanon depthLimit depth nextOff rest tailMembers htail
                  rcases hwfk with ⟨hdle, hkval, hklen⟩
                  refine ⟨⟨hdle, hkval, hklen, hwfv, hwft⟩, ?_, ?_⟩
                  · simp only [Node.encodeObjectMembers, Node.encodeList, List.length_append] at hlenk ⊢
                    omega
                  · intro hr
                    rw [hcanonk hr, hcanonv hr, hcanont hr]
                    simp [Node.encodeObjectMembers, Node.encodeList, List.append_assoc]
          | null | bool _ | int _ | int5 _ | float _ | float5 _ | array _ | object _ =>
            cases hd

theorem decodeWith_wellFormed {reqCanon : Bool} {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith reqCanon depthLimit bytes = .ok n) :
    n.WellFormed depthLimit := by
  unfold decodeWith at hd
  dsimp only at hd
  cases h1 : decodeOneAux reqCanon depthLimit (2 * bytes.toList.length + 1) 1 0 bytes.toList with
  | error e => rw [h1] at hd; cases hd
  | ok res =>
    rcases res with ⟨node, rest, consumed⟩
    rw [h1] at hd
    dsimp only at hd
    split at hd
    · cases hd
      exact ((decodeOneAux_wellFormed_and_canonical _).1 _ _ _ _ _ _ _ _ h1).1
    · cases hd

theorem encode_length_le_of_decodeWith {reqCanon : Bool} {depthLimit : Nat} {bytes : Bytes}
    {n : Node} (hd : decodeWith reqCanon depthLimit bytes = .ok n) :
    (encode n).length ≤ bytes.length := by
  unfold decodeWith at hd
  dsimp only at hd
  cases h1 : decodeOneAux reqCanon depthLimit (2 * bytes.toList.length + 1) 1 0 bytes.toList with
  | error e => rw [h1] at hd; cases hd
  | ok res =>
    rcases res with ⟨node, rest, consumed⟩
    rw [h1] at hd
    dsimp only at hd
    split at hd
    · cases hd
      have hle := ((decodeOneAux_wellFormed_and_canonical _).1 _ _ _ _ _ _ _ _ h1).2.1
      simp only [encode, Node.encode, Bytes.length_ofList, Bytes.length_toList] at hle ⊢
      omega
    · cases hd

theorem encode_decodeCanonical {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith true depthLimit bytes = .ok n) :
    encode n = bytes := by
  unfold decodeWith at hd
  dsimp only at hd
  cases h1 : decodeOneAux true depthLimit (2 * bytes.toList.length + 1) 1 0 bytes.toList with
  | error e => rw [h1] at hd; cases hd
  | ok res =>
    rcases res with ⟨node, rest, consumed⟩
    rw [h1] at hd
    dsimp only at hd
    split at hd
    · rename_i hrest
      simp only [List.isEmpty_iff] at hrest
      subst hrest
      cases hd
      have hbytes := ((decodeOneAux_wellFormed_and_canonical _).1 _ _ _ _ _ _ _ _ h1).2.2 rfl
      simp only [List.append_nil] at hbytes
      apply Bytes.ext
      simp [encode, Node.encode, hbytes]
    · cases hd

theorem decode_encode_idempotent {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith false depthLimit bytes = .ok n) :
    decodeWith false depthLimit (encode n) = .ok n ∧
    decodeWith true depthLimit (encode n) = .ok n := by
  have hwf := decodeWith_wellFormed hd
  exact ⟨decodeWith_encode false depthLimit hwf, decodeWith_encode true depthLimit hwf⟩

theorem encode_injective_on_wellFormed {depthLimit : Nat} {n₁ n₂ : Node}
    (h₁ : n₁.WellFormed depthLimit) (h₂ : n₂.WellFormed depthLimit)
    (heq : encode n₁ = encode n₂) : n₁ = n₂ := by
  have d₁ := decodeWith_encode false depthLimit h₁
  have d₂ := decodeWith_encode false depthLimit h₂
  rw [heq] at d₁
  rw [d₁] at d₂
  exact Except.ok.inj d₂

/-! ## Validity level hierarchy (`strictCanonical → strict → superficial`) and separations -/

private theorem decodeOneAux_mono_reqCanon :
    ∀ (fuel : Nat),
      (∀ (depthLimit depth off : Nat) (bs : List UInt8) (res : Node × List UInt8 × Nat),
        decodeOneAux true depthLimit fuel depth off bs = .ok res →
        decodeOneAux false depthLimit fuel depth off bs = .ok res) ∧
      (∀ (depthLimit depth off : Nat) (bs : List UInt8) (items : List Node),
        decodeArrayAux true depthLimit fuel depth off bs = .ok items →
        decodeArrayAux false depthLimit fuel depth off bs = .ok items) ∧
      (∀ (depthLimit depth off : Nat) (bs : List UInt8) (members : List (Key × Node)),
        decodeObjectAux true depthLimit fuel depth off bs = .ok members →
        decodeObjectAux false depthLimit fuel depth off bs = .ok members) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ hd; simp [decodeOneAux] at hd
    · intro _ _ _ bs _ hd; cases bs <;> simp [decodeArrayAux] at hd ⊢; exact hd
    · intro _ _ _ bs _ hd; cases bs <;> simp [decodeObjectAux] at hd ⊢; exact hd
  | succ f ih =>
    rcases ih with ⟨ihOne, ihArr, ihObj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro depthLimit depth off bs res hd
      simp only [decodeOneAux] at hd ⊢
      split at hd
      · cases hd
      · rename_i hdepth
        simp only [hdepth, ↓reduceIte]
        cases hpre : Header.decodePrefix off bs with
        | error e => rw [hpre] at hd; cases hd
        | ok pair =>
          rcases pair with ⟨h, afterHeader⟩
          rw [hpre] at hd; dsimp only at hd ⊢
          split at hd
          · cases hd
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            split at hd
            · cases hd
            · rename_i hlen
              simp only [hlen, ↓reduceIte]
              cases htag : h.tag <;> rw [htag] at hd <;> dsimp only at hd ⊢
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · exact hd
              · cases harr : decodeArrayAux true depthLimit f (depth + 1)
                    (off + h.headerLen) (afterHeader.take h.payloadSize) with
                | error e => rw [harr] at hd; cases hd
                | ok items =>
                  rw [harr] at hd
                  rw [ihArr _ _ _ _ _ harr]
                  exact hd
              · cases hobj : decodeObjectAux true depthLimit f (depth + 1)
                    (off + h.headerLen) (afterHeader.take h.payloadSize) with
                | error e => rw [hobj] at hd; cases hd
                | ok members =>
                  rw [hobj] at hd
                  rw [ihObj _ _ _ _ _ hobj]
                  exact hd
    · intro depthLimit depth off bs items hd
      cases bs with
      | nil => simp [decodeArrayAux] at hd ⊢; exact hd
      | cons b bs' =>
        simp only [decodeArrayAux] at hd ⊢
        cases h1 : decodeOneAux true depthLimit f depth off (b :: bs') with
        | error e => rw [h1] at hd; cases hd
        | ok res1 =>
          rcases res1 with ⟨item, rest, nextOff⟩
          rw [h1] at hd; dsimp only at hd
          rw [ihOne _ _ _ _ _ h1]
          dsimp only
          cases h2 : decodeArrayAux true depthLimit f depth nextOff rest with
          | error e => rw [h2] at hd; cases hd
          | ok tailItems =>
            rw [h2] at hd
            rw [ihArr _ _ _ _ _ h2]
            exact hd
    · intro depthLimit depth off bs members hd
      cases bs with
      | nil => simp [decodeObjectAux] at hd ⊢; exact hd
      | cons b bs' =>
        simp only [decodeObjectAux] at hd ⊢
        cases hk : decodeOneAux true depthLimit f depth off (b :: bs') with
        | error e => rw [hk] at hd; cases hd
        | ok resk =>
          rcases resk with ⟨keyNode, afterKey, valOff⟩
          rw [hk] at hd; dsimp only at hd
          rw [ihOne _ _ _ _ _ hk]
          dsimp only
          cases keyNode with
          | text kind keyPayload =>
            dsimp only at hd ⊢
            cases afterKey with
            | nil => cases hd
            | cons b2 bs2 =>
              dsimp only at hd ⊢
              cases hv : decodeOneAux true depthLimit f depth valOff (b2 :: bs2) with
              | error e => rw [hv] at hd; cases hd
              | ok resv =>
                rcases resv with ⟨valNode, rest, nextOff⟩
                rw [hv] at hd; dsimp only at hd
                rw [ihOne _ _ _ _ _ hv]
                dsimp only
                cases htail : decodeObjectAux true depthLimit f depth nextOff rest with
                | error e => rw [htail] at hd; cases hd
                | ok tailMembers =>
                  rw [htail] at hd
                  rw [ihObj _ _ _ _ _ htail]
                  exact hd
          | null | bool _ | int _ | int5 _ | float _ | float5 _ | array _ | object _ =>
            cases hd

theorem decodeWith_canonical_implies_strict {depthLimit : Nat} {bytes : Bytes} {n : Node}
    (hd : decodeWith true depthLimit bytes = .ok n) :
    decodeWith false depthLimit bytes = .ok n := by
  unfold decodeWith at hd ⊢
  dsimp only at hd ⊢
  cases h1 : decodeOneAux true depthLimit (2 * bytes.toList.length + 1) 1 0 bytes.toList with
  | error e => rw [h1] at hd; cases hd
  | ok res =>
    rw [h1] at hd
    rw [(decodeOneAux_mono_reqCanon _).1 _ _ _ _ _ h1]
    exact hd

theorem checkStrict_implies_checkSuperficial {bytes : Bytes}
    (h : checkStrict maxDepth bytes = true) :
    checkSuperficial bytes = true := by
  have hok : ∃ n, decodeWith false maxDepth bytes = .ok n := by
    unfold checkStrict at h
    cases hd : decodeWith false maxDepth bytes with
    | error e => rw [hd] at h; cases h
    | ok n => exact ⟨n, rfl⟩
  rcases hok with ⟨n, hd⟩
  unfold checkSuperficial
  dsimp only
  cases hbs : bytes.toList with
  | nil =>
    unfold decodeWith at hd
    dsimp only at hd
    rw [hbs] at hd
    simp [decodeOneAux, Header.decodePrefix, maxDepth] at hd
  | cons first rest =>
    unfold decodeWith at hd
    dsimp only at hd
    rw [hbs] at hd
    cases h1 : decodeOneAux false maxDepth (2 * (first :: rest).length + 1) 1 0 (first :: rest) with
    | error _ => rw [h1] at hd; cases hd
    | ok res =>
      rcases res with ⟨node, tailRest, consumed⟩
      rw [h1] at hd
      dsimp only at hd
      have htail_nil : tailRest = [] := by
        split at hd
        · rename_i hempty; exact List.isEmpty_iff.mp hempty
        · cases hd
      subst htail_nil
      simp only [decodeOneAux, show ¬ (1 > maxDepth) by decide, ↓reduceIte] at h1
      cases hpre : Header.decodePrefix 0 (first :: rest) with
      | error _ => rw [hpre] at h1; cases h1
      | ok pair =>
        rcases pair with ⟨hdr, afterHeader⟩
        rw [hpre] at h1
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1
        split at h1
        · cases h1
        · rename_i hlen
          have hafter_ge : hdr.payloadSize ≤ afterHeader.length := Nat.le_of_not_lt hlen
          have hdrop_nil : afterHeader.drop hdr.payloadSize = [] := by
            cases htag : hdr.tag <;> rw [htag] at h1 <;> dsimp only at h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · split at h1
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
              · cases h1
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
            · cases harr : decodeArrayAux false maxDepth (2 * (first :: rest).length) (1 + 1)
                  (0 + hdr.headerLen) (afterHeader.take hdr.payloadSize) with
              | error _ => rw [harr] at h1; cases h1
              | ok _ => rw [harr] at h1; simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
            · cases hobj : decodeObjectAux false maxDepth (2 * (first :: rest).length) (1 + 1)
                  (0 + hdr.headerLen) (afterHeader.take hdr.payloadSize) with
              | error _ => rw [hobj] at h1; cases h1
              | ok _ => rw [hobj] at h1; simp only [Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.1
          have hlen_eq : hdr.payloadSize = afterHeader.length := by
            have := List.drop_eq_nil_iff.mp hdrop_nil
            omega
          have hatomic : hdr.tag.isAtomic = true → hdr.payloadSize = 0 := by
            intro hat
            have hhdr_pos := (sizeForm_headerLen_bounds hdr.sizeForm).1
            cases htag : hdr.tag <;> rw [htag] at hat h1 <;> dsimp only at h1
            · split at h1
              · rename_i heq1; have := beq_iff_eq.mp heq1; simp only [Header.headerLen] at this; omega
              · cases h1
            · split at h1
              · rename_i heq1; have := beq_iff_eq.mp heq1; simp only [Header.headerLen] at this; omega
              · cases h1
            · split at h1
              · rename_i heq1; have := beq_iff_eq.mp heq1; simp only [Header.headerLen] at this; omega
              · cases h1
            · cases hat
            · cases hat
            · cases hat
            · cases hat
            · cases hat
            · cases hat
            · cases hat
            · cases hat
            · cases hat
            · cases hat
          have hat_false : (hdr.tag.isAtomic && (hdr.payloadSize != 0)) = false := by
            cases hat : hdr.tag.isAtomic
            · simp
            · simp [hatomic hat]
          dsimp only
          rw [hlen_eq]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hlen_eq, hat_false]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · exact h

theorem checkSuperficial_not_implies_checkStrict :
    ∃ b : Bytes, checkSuperficial b = true ∧ checkStrict maxDepth b = false := by
  refine ⟨Bytes.ofList [0xc0, 0x00], ?_, ?_⟩
  · simp only [checkSuperficial, Bytes.toList_ofList]
    decide
  · simp [checkStrict, decodeWith, Bytes.toList_ofList, decodeOneAux, maxDepth,
          Header.decodePrefix, Tag.ofCode?, Header.headerLen, SizeForm.headerLen,
          SizeForm.extraBytes, Except.isOk, Except.toBool]

theorem checkStrict_not_implies_strictCanonical :
    ∃ b : Bytes, checkStrict maxDepth b = true ∧
      checkValidity (.strictCanonical maxDepth) b = false := by
  refine ⟨Bytes.ofList [0xc3, 0x01, 0x35], ?_, ?_⟩
  · simp [checkStrict, decodeWith, Bytes.toList_ofList, decodeOneAux, maxDepth,
          Header.decodePrefix, Tag.ofCode?, Header.headerLen, SizeForm.headerLen,
          SizeForm.extraBytes, validIntPayload, isAsciiDigit, Except.isOk, Except.toBool]
  · simp [checkValidity, decodeWith, Bytes.toList_ofList, decodeOneAux, maxDepth,
          Header.decodePrefix, Tag.ofCode?, Header.isCanonical, SizeForm.isCanonical,
          SizeForm.canonical, Except.isOk, Except.toBool]

end Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec
