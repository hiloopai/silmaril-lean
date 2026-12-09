module

public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
import Silmaril.Formats.Ascii.Checked.Thms
import Silmaril.Formats.Tokenization.Literal.Thms

/-! # Checked vocabulary diagrams

The examples use sparse IDs and the checked constructor. The same bytes can
be looked up in two namespaces, and the two bytes of UTF-8 `é` can be consumed
as separate ordinary spellings. Adding the complete spelling gives a second
parse, while carrying the first parse over preserves both of its byte spans.
-/

namespace Silmaril.Formats.Tokenization.Vocabulary.Examples

open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Vocabulary
open Silmaril.Formats.Ascii.Checked (Text)
open Literal

private def rows : List (Nat × Row) :=
  [(7, .spelled .ordinary [0x41]), (11, .unspelled), (23, .spelled .ordinary []),
   (47, .spelled .special [0x41]), (251, .spelled .ordinary [0xc3]),
   (252, .spelled .ordinary [0xa9])]

private def extra : List (Nat × Row) := [(900, .spelled .ordinary [0xc3, 0xa9])]

private def small : Compiled := (Compiled.ofRows? rows).get (by decide)
private def large : Compiled := (Compiled.ofRows? (rows ++ extra)).get (by decide)

example : small.row? 8 = none := by decide
example : small.row? 11 = some .unspelled := by decide
example : (small.create? 11).isSome = true := by decide
example : small.decodeNat? .ordinary 11 = none := by decide
example : small.decodeNat? .ordinary 23 = some [] := by decide
example : small.lookupNat? .ordinary [] = some 23 := by decide
example : small.lookupNat? .ordinary [0x41] = some 7 := by decide
example : small.lookupNat? .special [0x41] = some 47 := by decide
example : small.decodeNat? .ordinary 47 = none := by decide
example : small.decodeNat? .special 47 = some [0x41] := by decide

example : (Compiled.ofRows? [(7, .unspelled), (7, .spelled .ordinary [])]).isSome = false :=
  by decide

example : (Compiled.ofRows? (rows ++ [(901, .spelled .special [0x41])])).isSome = false :=
  by decide

private def lead : small.Id := (small.create? 251).get (by decide)
private def trail : small.Id := (small.create? 252).get (by decide)

-- The forward and reverse arrows of the byte/typed-ID/Nat diagram.
example : small.lookup? .ordinary [0xc3] = some lead := by decide
example : small.lookupBytesLike? .ordinary ([0xc3] : Bytes).toByteArray = some lead := by decide
example : (small.lookupNat? .ordinary [0xc3]).bind small.create? = some lead := by decide
example : small.decode? .ordinary lead = some [0xc3] := by decide
example : small.decodeNat? .ordinary lead.erase = some [0xc3] := by decide
example : String.fromUTF8? ([0xc3] : Bytes).toByteArray = none := by decide

private def checkedA : Text := (Text.ofString? "A").get (by decide)

-- A checked ASCII key reaches the same lookup via bytes or string lowering.
example : small.lookupNat? .ordinary checkedA.toBytes =
    (CharTrie.ofEntries [("A", 7)]).lower.lookup (utf8 checkedA.toString) := by
  rw [CharTrie.lookup_lower_utf8, CharTrie.lookup_ofEntries]
  decide

private theorem included : small.Included large := fun {_ _} h =>
  Catalog.row?_eq_some_iff.mpr (List.mem_append_left extra (Catalog.row?_eq_some_iff.mp h))

example : large.lookup? .ordinary [0xc3] = some (Compiled.embed included lead) :=
  Compiled.lookup?_embed included (by decide)

private def pieces : List (Piece small.Id) := [⟨lead, [0xc3]⟩, ⟨trail, [0xa9]⟩]

private theorem parsed : small.Parse pieces [0xc3, 0xa9] :=
  ⟨[0xc3], [0xa9], ⟨rfl, by decide, rfl⟩,
    ⟨[0xa9], [], ⟨rfl, by decide, rfl⟩, rfl, rfl⟩, rfl⟩

example : large.Parse (pieces.map (Piece.map (Compiled.embed included))) [0xc3, 0xa9] :=
  Compiled.parse_embed included parsed

example :
    (locate 9 (pieces.map (Piece.map (Compiled.embed included)))).map
      (fun item => (item.start, item.stop, item.token.lexeme)) =
    [(9, 10, [0xc3]), (10, 11, [0xa9])] := by decide

private def combined : large.Id := (large.create? 900).get (by decide)

example : large.Parse [⟨combined, [0xc3, 0xa9]⟩] [0xc3, 0xa9] :=
  ⟨[0xc3, 0xa9], [], ⟨rfl, by decide, rfl⟩, rfl, rfl⟩

example : small.lookupNat? .ordinary [0xc3, 0xa9] = none := by decide

end Silmaril.Formats.Tokenization.Vocabulary.Examples
