module

public import Silmaril.Formats.Tokenization.BytesLike
public import Silmaril.Formats.Tokenization.Vocabulary.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.View.Defs
import Silmaril.Formats.Ascii.Checked.Thms
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.View

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary.Compiled

open Formats.Ascii.Checked (Text)

universe u

variable {v : Compiled} {kind : Kind} {token : v.Id}

/-- A successful Unicode view recovers exactly the qualified row spelling. -/
theorem decodeUtf8?_eq_some_iff {text : String} :
    v.decodeUtf8? kind token = some text ↔ v.decode? kind token = some (Utf8.encode text.toList) :=
  Proofs.Formats.Tokenization.Vocabulary.View.utf8_eq_some_iff

/-- An individual token has a Unicode view exactly when its own bytes form complete UTF-8. -/
theorem decodeUtf8?_isSome_iff :
    (v.decodeUtf8? kind token).isSome ↔
      ∃ bytes, v.decode? kind token = some bytes ∧ Utf8.IsWellFormed bytes :=
  Proofs.Formats.Tokenization.Vocabulary.View.utf8_isSome_iff

/-- A successful checked ASCII view recovers exactly the qualified row spelling. -/
theorem decodeAscii?_eq_some_iff {text : Text} :
    v.decodeAscii? kind token = some text ↔ v.decode? kind token = some text.toBytes :=
  Proofs.Formats.Tokenization.Vocabulary.View.ascii_eq_some_iff

/-- The ASCII view gives the same text as decoding the spelling as UTF-8. -/
theorem decodeUtf8?_of_decodeAscii? {text : Text} (h : v.decodeAscii? kind token = some text) :
    v.decodeUtf8? kind token = some text.toString := by
  apply decodeUtf8?_eq_some_iff.mpr
  rw [show Utf8.encode text.toString.toList = text.toBytes from Text.utf8_of_text text]
  exact decodeAscii?_eq_some_iff.mp h

variable {Seq : Type u} [TokenListLike Seq v.Id] {tokens : Seq}

/-- The executable byte view implements the existing lifted family denotation. -/
theorem decodeStreamBytes?_eq_some_iff {bytes : Bytes} :
    v.decodeStreamBytes? kind tokens = some bytes ↔ denote (v.family kind) tokens bytes :=
  Proofs.Formats.Tokenization.Vocabulary.View.streamBytes_eq_some_iff

/-- A stream has a Unicode view exactly when its concatenated spelling is well-formed UTF-8. -/
theorem decodeStreamUtf8?_isSome_iff :
    (v.decodeStreamUtf8? kind tokens).isSome ↔
      ∃ bytes, v.decodeStreamBytes? kind tokens = some bytes ∧ Utf8.IsWellFormed bytes :=
  Proofs.Formats.Tokenization.Vocabulary.View.utf8_isSome_iff

/-- Re-encoding a successful stream Unicode view gives its denoted bytes, and conversely. -/
theorem decodeStreamUtf8?_eq_some_iff {text : String} :
    v.decodeStreamUtf8? kind tokens = some text ↔
      denote (v.family kind) tokens (Utf8.encode text.toList) :=
  Proofs.Formats.Tokenization.Vocabulary.View.utf8_eq_some_iff.trans decodeStreamBytes?_eq_some_iff

/-- Checked ASCII transports the same stream denotation through its byte projection. -/
theorem decodeStreamAscii?_eq_some_iff {text : Text} :
    v.decodeStreamAscii? kind tokens = some text ↔ denote (v.family kind) tokens text.toBytes :=
  Proofs.Formats.Tokenization.Vocabulary.View.ascii_eq_some_iff.trans decodeStreamBytes?_eq_some_iff

/-- The ASCII and Unicode stream views agree whenever the ASCII view succeeds. -/
theorem decodeStreamUtf8?_of_decodeStreamAscii? {text : Text}
    (h : v.decodeStreamAscii? kind tokens = some text) :
    v.decodeStreamUtf8? kind tokens = some text.toString := by
  apply decodeStreamUtf8?_eq_some_iff.mpr
  rw [show Utf8.encode text.toString.toList = text.toBytes from Text.utf8_of_text text]
  exact decodeStreamAscii?_eq_some_iff.mp h

/-- Opt in to the partial byte encoder for the vocabulary's qualified stream denotation. -/
@[reducible] def streamByteEncoder (v : Compiled) (kind : Kind) [TokenListLike Seq v.Id] :
    @BytesLike.PartialEncoder Seq (toBytesLike (v.family kind)) := by
  letI : BytesLike Seq := toBytesLike (v.family kind)
  exact {
    encode := v.decodeStreamBytes? kind
    sound := fun _ _ h => decodeStreamBytes?_eq_some_iff.mp h
    complete := fun _ ⟨bytes, h⟩ => ⟨bytes, decodeStreamBytes?_eq_some_iff.mpr h⟩ }

end Silmaril.Formats.Tokenization.Vocabulary.Compiled
