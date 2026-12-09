module

import Silmaril.Formats.Tokenization.Vocabulary.Restriction.LongestPrefix.Thms
import all Silmaril.Formats.Tokenization.Literal.Scanner.Defs

/-! # Checked examples of vocabulary restrictions -/

namespace Silmaril.Formats.Tokenization.Vocabulary.Restriction.Examples

open Silmaril.Formats.Tokenization

private def ambient : Catalog :=
  (Catalog.check? [(7, .spelled .ordinary [0x41]), (17, .spelled .ordinary [0x42]),
    (700, .spelled .ordinary [0x41, 0x42]), (11, .unspelled),
    (23, .spelled .ordinary []), (47, .spelled .special [0x41])]).get (by decide)

private def left : Restriction ambient := {id | id.erase ∈ ([7, 17, 11, 23] : List Nat)}
private def right : Restriction ambient := {id | id.erase ∈ ([700, 11, 47] : List Nat)}

local instance : DecidablePred (· ∈ left) := fun id =>
  inferInstanceAs (Decidable (id.erase ∈ ([7, 17, 11, 23] : List Nat)))

local instance : DecidablePred (· ∈ right) := fun id =>
  inferInstanceAs (Decidable (id.erase ∈ ([700, 11, 47] : List Nat)))

local instance : DecidablePred (· ∈ (⊤ : Restriction ambient)) := fun _ => .isTrue mem_top
local instance : DecidablePred (· ∈ (⊥ : Restriction ambient)) := fun _ => .isFalse not_mem_bot

private def a : ambient.Id := (ambient.create? 7).get (by decide)
private def b : ambient.Id := (ambient.create? 17).get (by decide)
private def ab : ambient.Id := (ambient.create? 700).get (by decide)

example : ¬ left ≤ right := fun h => (by decide : a ∉ right) (h (by decide))
example : ¬ right ≤ left := fun h => (by decide : ab ∉ left) (h (by decide))
private theorem leftIncluded : left.compile.Included (left ⊔ right).compile :=
  compile_included_iff.mpr le_sup_left

private def leftA : left.compile.Id := (left.compile.create? 7).get (by decide)

example : ((listLiftFunctor.map (Compiled.inclusionHom .ordinary leftIncluded)).fn [leftA]).map
    Catalog.Id.erase = [7] := by decide

example : (left ⊓ right).compile.Included right.compile := compile_included_iff.mpr inf_le_right
example : left ⊔ ⊥ = left := sup_bot_eq _
example : right ⊓ ⊤ = right := inf_top_eq _

example : (left ⊓ right).compile.catalog.rows = [(11, .unspelled)] := by decide
example : (left ⊔ right).compile.catalog.rows = ambient.rows := by decide
example : (⊤ : Restriction ambient).compile.catalog.rows = ambient.rows := by decide
example : (⊥ : Restriction ambient).compile.catalog.rows = [] := by decide
example : (left ⊔ right).compile.lookupNat? .ordinary [] = some 23 := by decide
example : (left ⊔ right).compile.lookupNat? .ordinary [0x41] = some 7 := by decide
example : (left ⊔ right).compile.lookupNat? .special [0x41] = some 47 := by decide

private def splitPieces : List (Piece ambient.Id) := [⟨a, [0x41]⟩, ⟨b, [0x42]⟩]
private def wholePieces : List (Piece ambient.Id) := [⟨ab, [0x41, 0x42]⟩]
private def mixedPieces : List (Piece ambient.Id) := [⟨a, [0x41]⟩, ⟨ab, [0x41, 0x42]⟩]

private theorem split_parses : left.Parse splitPieces [0x41, 0x42] :=
  ⟨⟨[0x41], [0x42], ⟨rfl, by decide, rfl⟩,
      ⟨[0x42], [], ⟨rfl, by decide, rfl⟩, rfl, rfl⟩, rfl⟩, by decide⟩

private theorem whole_parses : right.Parse wholePieces [0x41, 0x42] :=
  ⟨⟨[0x41, 0x42], [], ⟨rfl, by decide, rfl⟩, rfl, rfl⟩, by decide⟩

-- Both byte languages admit "AB", using different ambient piece lists.
example : (∃ pieces, left.Parse pieces [0x41, 0x42]) ∧
    (∃ pieces, right.Parse pieces [0x41, 0x42]) :=
  ⟨⟨splitPieces, split_parses⟩, ⟨wholePieces, whole_parses⟩⟩

-- The common unspelled row cannot parse bytes.
example : ¬ ∃ pieces, (left ⊓ right).Parse pieces [0x41, 0x42] := by
  rintro ⟨pieces, parsed, selected⟩
  cases pieces with
  | nil => simp [Compiled.Parse, lift] at parsed
  | cons p ps =>
    have keep := selected p (List.mem_cons_self ..)
    have leftId : p.id.erase ∈ ([7, 17, 11, 23] : List Nat) := keep.1
    have rightId : p.id.erase ∈ ([700, 11, 47] : List Nat) := keep.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at leftId rightId
    have idEq : p.id.erase = 11 := by omega
    have spelling : (Compiled.compile ambient).decodeNat? .ordinary p.id.erase = some p.bytes :=
      (Compiled.decodeNat?_erase (Compiled.compile ambient) .ordinary p.id).trans
        ((Compiled.parse_iff.mp parsed).1 p (List.mem_cons_self ..)).2
    have unspelled : (Compiled.compile ambient).decodeNat? .ordinary 11 = none := by decide
    rw [idEq, unspelled] at spelling
    cases spelling

private theorem mixed_parses : (left ⊔ right).Parse mixedPieces [0x41, 0x41, 0x42] :=
  ⟨⟨[0x41], [0x41, 0x42], ⟨rfl, by decide, rfl⟩,
      ⟨[0x41, 0x42], [], ⟨rfl, by decide, rfl⟩, rfl, rfl⟩, rfl⟩, by decide⟩

-- The join can use one piece from each side, including after compilation.
example : ∃ source, (left ⊔ right).compile.Parse source [0x41, 0x41, 0x42] ∧
    source.map (Piece.map (Compiled.embed (left ⊔ right).compile_included)) = mixedPieces :=
  parse_compile_iff.mpr mixed_parses

example : ¬ left.Parse mixedPieces [0x41, 0x41, 0x42] := fun h =>
  (by decide : ab ∉ left) (h.2 ⟨ab, [0x41, 0x42]⟩ (by decide))

example : ¬ right.Parse mixedPieces [0x41, 0x41, 0x42] := fun h =>
  (by decide : a ∉ right) (h.2 ⟨a, [0x41]⟩ (by decide))

private theorem ambientScanWithMiss :
    (Compiled.compile ambient).scanLongestPrefix [0xff, 0x41, 0x42] =
      [⟨[0xff], .unknown⟩, ⟨[0x41, 0x42], .matched 700⟩] := by decide +kernel

-- A miss probes every nonempty prefix before consuming one byte.
example : (Compiled.compile ambient).longestPrefixQueries [0xff, 0x41, 0x42] =
    [[0xff, 0x41, 0x42], [0xff, 0x41], [0xff], [0x41, 0x42]] := by decide +kernel

-- Keeping AB suffices for agreement even after removing the ordinary A and B.
example : (Compiled.compile ambient).scanLongestPrefix [0xff, 0x41, 0x42] =
    right.compile.scanLongestPrefix [0xff, 0x41, 0x42] := by
  apply right.scanLongestPrefix_eq_of_retained
  intro key id member
  rw [ambientScanWithMiss] at member
  simp at member
  obtain ⟨_, rfl⟩ := member
  exact ⟨ab, rfl, by decide⟩

-- Removing AB changes the deterministic choice, but the split parse still lifts.
example :
    (Compiled.compile ambient).scanLongestPrefix [0x41, 0x42] =
      [⟨[0x41, 0x42], .matched 700⟩] ∧
    left.compile.scanLongestPrefix [0x41, 0x42] = [⟨[0x41], .matched 7⟩, ⟨[0x42], .matched 17⟩] ∧
    ∃ source, left.compile.Parse source [0x41, 0x42] ∧
      source.map (Piece.map (Compiled.embed left.compile_included)) = splitPieces :=
  ⟨by decide +kernel, by decide +kernel, parse_compile_iff.mpr split_parses⟩

-- EOF and a miss both ignore the stored empty spelling.
example : left.compile.scanLongestPrefix [] = [] ∧
    left.compile.longestPrefixQueries [] = [] ∧
    left.compile.scanLongestPrefix [0xff] = [⟨[0xff], .unknown⟩] ∧
    left.compile.longestPrefixQueries [0xff] = [[0xff]] := by decide +kernel

-- The special A survives in right but does not participate in the ordinary scan.
example : right.compile.lookupNat? .special [0x41] = some 47 ∧
    right.compile.scanLongestPrefix [0x41] = [⟨[0x41], .unknown⟩] := by decide +kernel

end Silmaril.Formats.Tokenization.Vocabulary.Restriction.Examples
