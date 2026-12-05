module

import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Thms
import Silmaril.Formats.Tokenization.Vocabulary.Thms
import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms

/-! # Lookup and relational segmentation on the tiktoken fixtures -/

namespace Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

open Literal (utf8)

-- Exact trie queries distinguish keys sharing a prefix and qualify special markers separately.
example : cl100kParent.lookupNat? .ordinary (utf8 "h") = some 71 := by decide
example : cl100kParent.lookupNat? .ordinary (utf8 "he") = some 383 :=
  Compiled.lookupNat?_eq_some_iff.mpr
    (cl100kOrdinary_included (Compiled.lookupNat?_eq_some_iff.mp Cl100k.Ordinary.lookup_he))
example : o200kParent.lookupNat? .ordinary (utf8 "h") = some 71 := by decide
example : o200kParent.lookupNat? .ordinary (utf8 "he") = some 273 := by decide

example : cl100kParent.lookupNat? .special (utf8 "<|endoftext|>") = some 100257 :=
  Compiled.lookupNat?_eq_some_iff.mpr
    (cl100kSpecial_included (Compiled.lookupNat?_eq_some_iff.mp Cl100k.Special.lookup_endoftext))
example : cl100kParent.lookupNat? .special (utf8 "<|endofprompt|>") = some 100276 := by decide
example : o200kParent.lookupNat? .special (utf8 "<|endoftext|>") = some 199999 := by decide
example : o200kParent.lookupNat? .special (utf8 "<|endofprompt|>") = some 200018 := by decide
example : cl100kParent.lookupNat? .ordinary (utf8 "<|endoftext|>") = none := by decide
example : o200kParent.decodeNat? .ordinary 199999 = none := by decide
example : cl100kRestriction.lookupNat? .special (utf8 "<|endoftext|>") = some 100257 := by decide
example : o200kRestriction.lookupNat? .special (utf8 "<|endoftext|>") = some 199999 := by decide

private def euroLead : Bytes := [0xe2, 0x82]
private def euroTail : Bytes := [0xac]
private def euro : Bytes := utf8 "€"

example : String.fromUTF8? euroLead.toByteArray = none := by decide
example : String.fromUTF8? euroTail.toByteArray = none := by decide
example : String.fromUTF8? (euroLead ++ euroTail).toByteArray = some "€" := by decide

example : cl100kRestriction.lookupNat? .ordinary euro = none := by decide
example : o200kRestriction.lookupNat? .ordinary euro = none := by decide
example : cl100kParent.lookupNat? .ordinary euro = some 15406 := by decide
example : o200kParent.lookupNat? .ordinary euro = some 5087 := by decide

private def cl100kPieces : List (Piece cl100kRestriction.Id) :=
  [⟨(cl100kRestriction.create? 16275).get (by decide), euroLead⟩,
   ⟨(cl100kRestriction.create? 105).get (by decide), euroTail⟩]

private def o200kPieces : List (Piece o200kRestriction.Id) :=
  [⟨(o200kRestriction.create? 38207).get (by decide), euroLead⟩,
   ⟨(o200kRestriction.create? 105).get (by decide), euroTail⟩]

private theorem cl100kParsed : cl100kRestriction.Parse cl100kPieces euro :=
  ⟨euroLead, euroTail, ⟨rfl, by decide, rfl⟩,
    ⟨euroTail, [], ⟨rfl, by decide, rfl⟩, rfl, rfl⟩, rfl⟩

private theorem o200kParsed : o200kRestriction.Parse o200kPieces euro :=
  ⟨euroLead, euroTail, ⟨rfl, by decide, rfl⟩,
    ⟨euroTail, [], ⟨rfl, by decide, rfl⟩, rfl, rfl⟩, rfl⟩

private def cl100kLifted : List (Piece cl100kParent.Id) :=
  cl100kPieces.map (Piece.map (Compiled.embed cl100kRestriction_included))

private def o200kLifted : List (Piece o200kParent.Id) :=
  o200kPieces.map (Piece.map (Compiled.embed o200kRestriction_included))

example : cl100kParent.Parse cl100kLifted euro :=
  Compiled.parse_embed cl100kRestriction_included cl100kParsed

example : o200kParent.Parse o200kLifted euro :=
  Compiled.parse_embed o200kRestriction_included o200kParsed

-- Locate from a nonzero source offset. Both fragments keep their spelling and byte interval.
private def intervals {Id : Type} (pieces : List (Piece Id)) : List (Nat × Nat × Bytes) :=
  (locate 9 pieces).map fun item => (item.start, item.stop, item.token.lexeme)

example : intervals cl100kLifted = intervals cl100kPieces := by
  simp [cl100kLifted, intervals, locate_map, Function.comp_def, Literal.Scanner.Token.map]

example : intervals o200kLifted = intervals o200kPieces := by
  simp [o200kLifted, intervals, locate_map, Function.comp_def, Literal.Scanner.Token.map]

example : intervals cl100kLifted = [(9, 11, euroLead), (11, 12, euroTail)] := by decide
example : intervals o200kLifted = [(9, 11, euroLead), (11, 12, euroTail)] := by decide

-- A checked parent also admits the complete spelling as a single piece.
example : cl100kParent.Parse [⟨(cl100kParent.create? 15406).get (by decide), euro⟩] euro :=
  ⟨euro, [], ⟨rfl, by decide, rfl⟩, rfl, by simp⟩

example : o200kParent.Parse [⟨(o200kParent.create? 5087).get (by decide), euro⟩] euro :=
  ⟨euro, [], ⟨rfl, by decide, rfl⟩, rfl, by simp⟩

end Silmaril.Formats.Tokenization.Vocabulary.Tiktoken
