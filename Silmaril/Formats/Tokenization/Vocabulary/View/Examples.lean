module

import Silmaril.Formats.Tokenization.Vocabulary.View.Thms
import Silmaril.Prelude.Tokens.KernelLike

namespace Silmaril.Formats.Tokenization.Vocabulary.View.Examples

open Silmaril.Formats.Ascii.Checked (Text)

private def vocab : Compiled := (Compiled.ofRows?
  [(7, .unspelled), (11, .spelled .ordinary []), (23, .spelled .ordinary [0x21]),
   (47, .spelled .special [0x21]), (251, .spelled .ordinary [0xc3]),
   (252, .spelled .ordinary [0xa9]), (900, .spelled .ordinary [0xc3, 0xa9])]).get (by decide)

private def unspelled : vocab.Id := (vocab.create? 7).get (by decide)
private def empty : vocab.Id := (vocab.create? 11).get (by decide)
private def ordinary : vocab.Id := (vocab.create? 23).get (by decide)
private def special : vocab.Id := (vocab.create? 47).get (by decide)
private def lead : vocab.Id := (vocab.create? 251).get (by decide)
private def trail : vocab.Id := (vocab.create? 252).get (by decide)
private def whole : vocab.Id := (vocab.create? 900).get (by decide)

example : vocab.row? 8 = none ∧ vocab.create? 8 = none := by decide
example : vocab.row? 7 = some .unspelled ∧ vocab.row unspelled = .unspelled := by decide
example : vocab.row? 11 = some (.spelled .ordinary []) := by decide
example : vocab.decode? .ordinary unspelled = none ∧ vocab.decode? .ordinary empty = some [] :=
  by decide
example : vocab.decodeUtf8? .ordinary unspelled = none ∧
    vocab.decodeUtf8? .ordinary empty = some "" := by decide
example : (vocab.decodeAscii? .ordinary empty).map Text.toString = some "" := by decide

-- The same bytes can name different IDs in the two namespaces.
example : vocab.lookup? .ordinary [0x21] = some ordinary ∧
    vocab.lookup? .special [0x21] = some special := by decide
example : vocab.decodeUtf8? .ordinary special = none ∧
    vocab.decodeUtf8? .special special = some "!" := by decide
example : (vocab.decodeAscii? .special special).map Text.toString = some "!" := by decide

private def split : KTokens vocab.Id := KTokens.ofList [lead, trail]

example : vocab.decode? .ordinary lead = some [0xc3] ∧
    vocab.decode? .ordinary trail = some [0xa9] := by decide
example : vocab.decodeUtf8? .ordinary lead = none ∧ vocab.decodeUtf8? .ordinary trail = none :=
  by decide
example : vocab.decodeUtf8? .ordinary whole = some "é" ∧
    vocab.decodeAscii? .ordinary whole = none := by decide
example : vocab.decodeStreamBytes? .ordinary split = some [0xc3, 0xa9] := by decide
example : vocab.decodeStreamUtf8? .ordinary split = some "é" ∧
    vocab.decodeStreamAscii? .ordinary split = none := by decide
example : vocab.decodeStreamUtf8? .ordinary [lead] = none := by decide
example : vocab.decodeStreamBytes? .ordinary [lead, unspelled, trail] = none ∧
    vocab.decodeStreamBytes? .ordinary [ordinary, special] = none := by decide
example : vocab.decodeStreamUtf8? .ordinary ([] : List vocab.Id) = some "" ∧
    vocab.decodeStreamUtf8? .ordinary [empty] = some "" := by decide
example : (vocab.decodeStreamAscii? .ordinary [empty, ordinary]).map Text.toString = some "!" :=
  by decide

example : Tokenization.denote (vocab.family .ordinary) split (Utf8.encode "é".toList) :=
  Compiled.decodeStreamUtf8?_eq_some_iff.mp (by decide)

example : (vocab.streamByteEncoder (Seq := KTokens vocab.Id) .ordinary).encode split =
    some [0xc3, 0xa9] := by decide

end Silmaril.Formats.Tokenization.Vocabulary.View.Examples
