module

public import Silmaril.Formats.Compression.Snappy.Wire.Defs
import Silmaril.Formats.Compression.Snappy.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Snappy.Wire

open Silmaril.Formats.Compression.Snappy
open Silmaril.Formats.Compression.Snappy.Internal
open Silmaril.Formats.Compression.Snappy.Wire

theorem readLength_varint : ∀ {fuel : Nat} {input rest : List UInt8} {value : Nat},
    readLength fuel input = .ok (value, rest) →
    ∃ preamble, input = preamble ++ rest ∧ Varint fuel preamble value
  | 0, input, rest, value, read => by simp [readLength] at read
  | fuel + 1, [], rest, value, read => by simp [readLength] at read
  | fuel + 1, byte :: tail, rest, value, read => by
    unfold readLength at read
    simp only at read
    split at read
    · simp at read
    · split at read
      · rename_i _ final
        simp only [Except.ok.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        exact ⟨[byte], rfl, .last byte final⟩
      · rename_i _ continues
        cases high : readLength fuel tail with
        | error _ => simp [high, bind, Except.bind] at read
        | ok pair =>
          obtain ⟨high', tail'⟩ := pair
          simp only [high, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
          obtain ⟨rfl, rfl⟩ := read
          obtain ⟨preamble, split, varint⟩ := readLength_varint high
          refine ⟨byte :: preamble, by simp [split], ?_⟩
          have : byte.toNat % 128 = byte.toNat - 128 := by
            have := byte.toNat_lt; omega
          rw [this]
          exact .more byte (by omega) varint

theorem readLength_bound : ∀ {fuel : Nat} {input rest : List UInt8} {value : Nat},
    readLength (fuel + 1) input = .ok (value, rest) → value < 16 * 128 ^ fuel
  | fuel, [], rest, value, read => by simp [readLength] at read
  | 0, byte :: tail, rest, value, read => by
    unfold readLength at read
    simp only at read
    split at read
    · simp at read
    · rename_i small
      simp only [true_and, Nat.not_le] at small
      split at read
      · simp only [Except.ok.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        simp
        omega
      · simp [readLength, bind, Except.bind] at read
  | fuel + 1, byte :: tail, rest, value, read => by
    unfold readLength at read
    simp only at read
    split at read
    · simp at read
    · split at read
      · simp only [Except.ok.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        have : 128 ≤ 16 * 128 ^ (fuel + 1) := by
          have := Nat.one_le_two_pow (n := 7 * fuel)
          rw [Nat.pow_succ]
          have : 1 ≤ 128 ^ fuel := Nat.one_le_pow _ _ (by decide)
          omega
        omega
      · cases high : readLength (fuel + 1) tail with
        | error _ => simp [high, bind, Except.bind] at read
        | ok pair =>
          obtain ⟨high', tail'⟩ := pair
          simp only [high, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
          obtain ⟨rfl, rfl⟩ := read
          have bound := readLength_bound high
          have : byte.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
          rw [Nat.pow_succ]
          omega

theorem takeBytes_split {count : Nat} {input bytes rest : List UInt8}
    (read : takeBytes count input = .ok (bytes, rest)) :
    input = bytes ++ rest ∧ bytes.length = count := by
  unfold takeBytes at read
  simp only at read
  split at read
  · rename_i length
    simp only [Except.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨by simp [List.splitAt_eq], length⟩
  · simp at read

theorem readLE_split {count : Nat} {input rest : List UInt8} {value : Nat}
    (read : readLE count input = .ok (value, rest)) :
    ∃ field, input = field ++ rest ∧ field.length = count ∧ value = KBytes.leVal field := by
  unfold readLE at read
  cases taken : takeBytes count input with
  | error _ => simp [taken, bind, Except.bind] at read
  | ok pair =>
    obtain ⟨field, rest'⟩ := pair
    simp only [taken, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    obtain ⟨split, length⟩ := takeBytes_split taken
    exact ⟨field, split, length, rfl⟩

theorem element_of_read {input rest tail : List UInt8} {head : TagHead} {tag : Tag}
    (readHead : readTagHead input = .ok (head, rest))
    (readBody : head.readBody rest = .ok (tag, tail)) :
    ∃ bytes, input = bytes ++ tail ∧ Element bytes tag ∧ tag.size = head.size := by
  cases input with
  | nil => simp [readTagHead] at readHead
  | cons byte rest' =>
    unfold readTagHead at readHead
    simp only at readHead
    split at readHead
    · rename_i literal
      split at readHead
      · rename_i short
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at readHead
        obtain ⟨rfl, rfl⟩ := readHead
        unfold TagHead.readBody at readBody
        cases taken : takeBytes (byte.toNat / 4 + 1) rest' with
        | error _ => simp [taken, bind, Except.bind] at readBody
        | ok pair =>
          obtain ⟨bytes, tail'⟩ := pair
          simp only [taken, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at readBody
          obtain ⟨rfl, rfl⟩ := readBody
          obtain ⟨split, length⟩ := takeBytes_split taken
          exact ⟨byte :: bytes, by simp [split], .literalShort literal short length,
            by simp [Tag.size, TagHead.size, length]⟩
      · rename_i long
        cases extra : readLE (byte.toNat / 4 - 59) rest' with
        | error _ => simp [extra, bind, Except.bind] at readHead
        | ok pair =>
          obtain ⟨value, rest''⟩ := pair
          simp only [extra, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at readHead
          obtain ⟨rfl, rfl⟩ := readHead
          obtain ⟨field, fieldSplit, width, rfl⟩ := readLE_split extra
          unfold TagHead.readBody at readBody
          cases taken : takeBytes (KBytes.leVal field + 1) rest'' with
          | error _ => simp [taken, bind, Except.bind] at readBody
          | ok pair =>
            obtain ⟨bytes, tail'⟩ := pair
            simp only [taken, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at readBody
            obtain ⟨rfl, rfl⟩ := readBody
            obtain ⟨split, length⟩ := takeBytes_split taken
            exact ⟨byte :: (field ++ bytes), by simp [fieldSplit, split],
              .literalLong literal (by omega) width length, by simp [Tag.size, TagHead.size, length]⟩
    · rename_i kind
      cases low : readLE 1 rest' with
      | error _ => simp [low, bind, Except.bind] at readHead
      | ok pair =>
        obtain ⟨value, rest''⟩ := pair
        simp only [low, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at readHead
        obtain ⟨rfl, rfl⟩ := readHead
        obtain ⟨field, fieldSplit, width, rfl⟩ := readLE_split low
        simp only [TagHead.readBody, Except.ok.injEq, Prod.mk.injEq] at readBody
        obtain ⟨rfl, rfl⟩ := readBody
        match field, width with
        | [b], _ =>
          refine ⟨[byte, b], by simp [fieldSplit], ?_, by simp [Tag.size, TagHead.size]⟩
          have offset : 256 * (byte.toNat / 4 / 8) + KBytes.leVal [b] = 256 * (byte.toNat / 32) + b.toNat := by
            simp [KBytes.leVal, Nat.div_div_eq_div_mul]
          have length : byte.toNat / 4 % 8 + 4 = 4 + byte.toNat / 4 % 8 := by omega
          rw [offset, length]
          exact .copy1 kind
    · rename_i code notLiteral notCopy1
      cases offset : readLE (if byte.toNat % 4 = 2 then 2 else 4) rest' with
      | error _ => simp [offset, bind, Except.bind] at readHead
      | ok pair =>
        obtain ⟨value, rest''⟩ := pair
        simp only [offset, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at readHead
        obtain ⟨rfl, rfl⟩ := readHead
        obtain ⟨field, fieldSplit, width, rfl⟩ := readLE_split offset
        simp only [TagHead.readBody, Except.ok.injEq, Prod.mk.injEq] at readBody
        obtain ⟨rfl, rfl⟩ := readBody
        refine ⟨byte :: field, by simp [fieldSplit], ?_, by simp [Tag.size, TagHead.size]⟩
        by_cases two : byte.toNat % 4 = 2
        · simp only [two, ↓reduceIte] at width
          exact .copy2 two width
        · simp only [two, ↓reduceIte] at width
          have : byte.toNat % 4 = 3 := by
            have := Nat.mod_lt byte.toNat (show 4 > 0 by decide)
            have := mt notLiteral (by simp)
            have := mt notCopy1 (by simp)
            omega
          exact .copy4 this width

theorem readTags_elements : ∀ {fuel room : Nat} {input rest : List UInt8} {rev tags : List Tag},
    readTags fuel room input rev = .ok (tags, rest) →
    ∃ consumed read, input = consumed ++ rest ∧ Elements consumed read ∧
      tags = rev.reverse ++ read ∧ tagsSize read = room
  | _, 0, input, rest, rev, tags, readAll => by
    simp only [readTags, Except.ok.injEq, Prod.mk.injEq] at readAll
    obtain ⟨rfl, rfl⟩ := readAll
    exact ⟨[], [], rfl, .nil, by simp, rfl⟩
  | 0, _ + 1, input, rest, rev, tags, readAll => by simp [readTags] at readAll
  | fuel + 1, room + 1, input, rest, rev, tags, readAll => by
    unfold readTags at readAll
    cases headRead : readTagHead input with
    | error _ => simp [headRead, bind, Except.bind] at readAll
    | ok pair =>
      obtain ⟨head, afterHead⟩ := pair
      simp only [headRead, bind, Except.bind] at readAll
      split at readAll
      · simp [throw, throwThe, MonadExceptOf.throw] at readAll
      · rename_i fits
        cases bodyRead : head.readBody afterHead with
        | error _ => simp [bodyRead] at readAll
        | ok pair =>
          obtain ⟨tag, afterTag⟩ := pair
          simp only [bodyRead] at readAll
          obtain ⟨bytes, split, element, size⟩ := element_of_read headRead bodyRead
          obtain ⟨consumed, read, splitRest, elements, tagsEq, total⟩ := readTags_elements readAll
          refine ⟨bytes ++ consumed, tag :: read, by simp [split, splitRest], .cons element elements,
            by simp [tagsEq], ?_⟩
          simp only [tagsSize, List.map_cons, List.sum_cons] at total ⊢
          rw [size]
          omega

/-- Every block the existing reader parses with no unread suffix satisfies the
grammar, within the reader's output budget. -/
theorem parseMember_wire {limit : Nat} {input : List UInt8} {block : Block}
    (parsed : parseMember limit input = .ok (block, [])) :
    Block.Wire input block ∧ block.length ≤ limit := by
  unfold parseMember at parsed
  split at parsed
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at parsed
  · cases lengthRead : readLength 5 input with
    | error _ => simp [lengthRead, bind, Except.bind] at parsed
    | ok pair =>
      obtain ⟨size, rest⟩ := pair
      simp only [lengthRead, bind, Except.bind, pure, Except.pure] at parsed
      split at parsed
      · simp [throw, throwThe, MonadExceptOf.throw] at parsed
      · rename_i within
        cases tagsRead : readTags size size rest [] with
        | error _ => simp [tagsRead] at parsed
        | ok pair =>
          obtain ⟨tags, tail⟩ := pair
          simp only [tagsRead, Except.ok.injEq, Prod.mk.injEq] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          obtain ⟨preamble, split, varint⟩ := readLength_varint lengthRead
          obtain ⟨consumed, read, splitTags, elements, tagsEq, total⟩ := readTags_elements tagsRead
          have bound := readLength_bound (fuel := 4) lengthRead
          simp at tagsEq
          subst tagsEq
          refine ⟨⟨preamble, consumed, by simp [split, splitTags], ⟨varint, ?_⟩, elements, total⟩,
            by show size ≤ limit; omega⟩
          simp [maxLength]
          omega

/-- Every successful strict decode is the grammar's denotation, within the budget. -/
theorem decode_decodes {limit : Nat} {input out : List UInt8} (decoded : decode limit input = .ok out) :
    Decodes input out ∧ out.length ≤ limit := by
  obtain ⟨block, parsed, denotes, length, bound⟩ := Silmaril.Formats.Compression.Snappy.decode_sound decoded
  exact ⟨⟨block, (parseMember_wire parsed).1, denotes⟩, length ▸ bound⟩

end Silmaril.Proofs.Formats.Compression.Snappy.Wire
