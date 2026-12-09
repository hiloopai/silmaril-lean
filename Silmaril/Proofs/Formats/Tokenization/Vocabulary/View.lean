module

public import Silmaril.Formats.Tokenization.Vocabulary.View.Defs
import Silmaril.Formats.Ascii.Checked.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary.View

open Silmaril.Formats hiding Bytes
open Silmaril.Formats.Ascii.Checked (Text)
open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Vocabulary

universe u

private theorem fromUTF8_eq_some_iff {bytes : Bytes} {text : String} :
    String.fromUTF8? bytes.toByteArray = some text ↔ bytes = Utf8.encode text.toList := by
  constructor
  · intro h
    simpa only [List.toList_data_toByteArray] using Utf8.fromUTF8?_eq_some h
  · rintro rfl
    obtain ⟨result, decoded, chars⟩ := Utf8.fromUTF8?_encode text.toList
    simpa only [String.toList_inj.mp chars] using decoded

theorem utf8_eq_some_iff {spelling : Option Bytes} {text : String} :
    (spelling.bind fun bytes => String.fromUTF8? bytes.toByteArray) = some text ↔
      spelling = some (Utf8.encode text.toList) := by
  simp only [Option.bind_eq_some_iff, fromUTF8_eq_some_iff]
  simp

theorem utf8_isSome_iff {spelling : Option Bytes} :
    (spelling.bind fun bytes => String.fromUTF8? bytes.toByteArray).isSome ↔
      ∃ bytes, spelling = some bytes ∧ Utf8.IsWellFormed bytes := by
  cases spelling with
  | none => simp
  | some bytes =>
    simpa only [List.toList_data_toByteArray, Option.bind_some, Option.some.injEq,
      exists_eq_left'] using (Utf8.fromUTF8?_isSome_iff (b := bytes.toByteArray))

theorem ascii_eq_some_iff {spelling : Option Bytes} {text : Text} :
    spelling.bind Text.ofBytes? = some text ↔ spelling = some text.toBytes := by
  simp only [Option.bind_eq_some_iff, Text.ofBytes?_eq_some_iff]
  simp

private theorem mapM_decode_iff (v : Compiled) (kind : Kind) (tokens : List v.Id)
    (bytes : Bytes) :
    ((tokens.mapM (v.decode? kind)).map (encodeList id)) = some bytes ↔
      lift (v.family kind) tokens bytes := by
  induction tokens generalizing bytes with
  | nil => simp [encodeList]
  | cons token tokens ih =>
    cases head : v.decode? kind token <;> cases tail : tokens.mapM (v.decode? kind) <;>
      simp [head, tail, lift, Compiled.family, ← ih, encodeList, eq_comm]

theorem streamBytes_eq_some_iff {Seq : Type u} {v : Compiled} [TokenListLike Seq v.Id]
    {kind : Kind} {tokens : Seq} {bytes : Bytes} :
    v.decodeStreamBytes? kind tokens = some bytes ↔ denote (v.family kind) tokens bytes :=
  mapM_decode_iff v kind _ bytes

end Silmaril.Proofs.Formats.Tokenization.Vocabulary.View
