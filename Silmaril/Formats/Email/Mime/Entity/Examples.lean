module

import Silmaril.Formats.Email.Mime.Entity
meta import Silmaril.Formats.Email.Mime.Entity.CanonicalText.Defs

/-! # Exact wire examples for Internet MIME

The fixture IMF recognizes a finite table of complete inputs. The semantic
message is its Subject. The nested example goes through the public top-level
relation, both multipart delimiters, two part defaults and the embedded parser.
Literal expected octets are independent of the splitter and header parser. -/

namespace Silmaril.Formats.Email.Mime.Entity.Examples

open Transfer

private def ascii (s : String) : Octets := s.toUTF8.data.toList

example : mediaType? " (a(b\\)c)) TEXT / plain ; ChArSeT = \"US-ascii\" ; x = \"A\\\";B\"" =
    some ⟨"text", "plain", [("charset", "US-ascii"), ("x", "A\";B")]⟩ := by decide +kernel
example : (["text", "a/", "x-/v", "a/x-", "a/b;", "a/b; p=x/y", "a/b; a=\"x",
    "a/b (unterminated", "te xt/plain", "é/text"] : List String).all (fun s => (mediaType? s).isNone) :=
  by decide +kernel
example : version? "1.(agent)0" = some version10 ∧ version? "1.02" = some ⟨"1", "02"⟩ ∧
    version? "1.x" = none := by decide +kernel

private def metadata : List Field := [
  ⟨"Content-X-Tag", " one"⟩, ⟨"X-Other", "outside MIME"⟩, ⟨"content-id", " <a@b>"⟩,
  ⟨"Content-Description", " =?us-ascii?Q?A?="⟩, ⟨"Content-X-Tag", " two"⟩]

private def metaHeaders : Headers := {
  id := some " <a@b>", description := some " =?us-ascii?Q?A?=",
  extensions := [⟨"Content-X-Tag", " one"⟩, ⟨"Content-X-Tag", " two"⟩] }

example : HeaderSyntax (· = " <a@b>") .part metadata metaHeaders := ⟨by decide +kernel, by simp [metaHeaders]⟩
example : ¬ HeaderSyntax (fun _ => False) .part metadata metaHeaders := fun h => h.2 " <a@b>" (by decide)
example : headers? .part (metadata ++ [⟨"CONTENT-ID", "<z@b>"⟩]) = none := by decide +kernel
example : headers? .part [⟨"MIME-Version", "other"⟩] = some {} := by decide +kernel

private def media (t s : String) (ps : List (String × String) := []) : Headers :=
  { media := some ⟨t, s, ps⟩ }

private def dispatch (h : Headers) := plan? .receiver {} .ordinary h

example : dispatch (media "text" "x-future") = some (.leaf .sevenBit (.textPlain "us-ascii")) ∧
    dispatch (media "text" "x-future" [("charset", "x-future")]) = some (.leaf .sevenBit .octetStream) ∧
    dispatch (media "image" "x-future") = some (.leaf .sevenBit .octetStream) ∧
    dispatch (media "message" "x-future") = some (.leaf .sevenBit .octetStream) ∧
    dispatch (media "x-future" "stuff") = some (.leaf .sevenBit .octetStream) := by decide +kernel

example : dispatch (media "multipart" "x-future" [("p", "ignored"), ("boundary", "Ab")]) =
    some (.multipart .sevenBit .mixed "Ab") := by decide +kernel
example : dispatch (media "multipart" "mixed") = none ∧
    dispatch (media "multipart" "mixed" [("boundary", "a"), ("boundary", "b")]) = none := by decide +kernel
example : validBoundary (String.ofList (List.replicate 70 'a')) ∧
    !validBoundary (String.ofList (List.replicate 71 'a')) ∧ !validBoundary "a " ∧
    !validBoundary "" ∧ validBoundary "a b?c" := by decide +kernel

example : MultipartKind.alternative.present (· != 3) [1, 2, 3] = .preferred (some 2) := rfl
example (a b : Nat) : MultipartKind.parallel.present (fun _ => true) [a, b] =
    MultipartKind.parallel.present (fun _ => true) [b, a] := by
  exact congrArg Presentation.parallel (Quot.sound (List.Perm.swap ..))

-- Opening, intermediate and closing padding. The second part owns a final
-- CRLF. The first part ends mid-line. Case differs on a data line.
example : splitMultipart? "B" (ascii "pre\r\n--B \t\r\na\r\n--B\t\r\n--b\r\n\r\n--B-- \r\nepi") =
    some ⟨some (ascii "pre"), [ascii "a", ascii "--b\r\n"], some (ascii "epi")⟩ := by decide +kernel
example : splitMultipart? "B" (ascii "--B\r\n\r\n--B--") = some ⟨none, [[]], none⟩ ∧
    splitMultipart? "B" (ascii "\r\n--B\r\n\r\n--B--\r\n") = some ⟨some [], [[]], some []⟩ := by decide +kernel
example : (["--B--", "--B\r\n--B--", "--B\r\npart", "--B\npart\n--B--",
    "--B\r\npart\r\n--B-longer\r\nzzz\r\n--B--", "--B\r\npart\r\n--B--junk"] : List String).all
    (fun s => (splitMultipart? "B" (ascii s)).isNone) := by decide +kernel

-- Actual binary bytes survive CRLF splitting. Delimiters can end at EOF.
example : splitMultipart? "B" (ascii "--B\r\n" ++ [0, 255, 13] ++ ascii "\r\n--B--") =
    some ⟨none, [[0, 255, 13]], none⟩ := by decide +kernel

private def encoded : Headers := { mechanism := some "base64" }
private def mixed := media "multipart" "mixed" [("boundary", "B")]
private def digest := media "multipart" "digest" [("boundary", "D")]
private def encapsulated := media "message" "rfc822"
private def unknown := { mixed with mechanism := some "x-unavailable" }

example : dispatch { mixed with mechanism := some "base64" } = none ∧
    dispatch { encapsulated with mechanism := some "quoted-printable" } = none ∧
    dispatch { media "message" "partial" with mechanism := some "8bit" } = none ∧
    dispatch { media "message" "external-body" with mechanism := some "binary" } = none := by decide +kernel
example : dispatch unknown = some .opaque ∧ plan? .conforming {} .ordinary unknown = none := by decide +kernel
example : dispatch (media "message" "partial" [("number", "2"), ("total", "3"), ("id", "Ab")]) =
    some (.partialMessage ⟨"Ab", 2, some 3⟩) ∧
    dispatch (media "message" "partial" [("id", "Ab"), ("number", "0")]) = none ∧
    dispatch (media "message" "external-body" [("access-type", "Local-File")]) =
    some (.externalBody "local-file") := by decide +kernel

private def leafFrame : Frame :=
  ⟨ascii "Content-Transfer-Encoding: base64\r\n", [⟨"Content-Transfer-Encoding", " base64"⟩], some (ascii "QQ==")⟩

private def innerMessage : Frame :=
  ⟨ascii "Subject: news\r\n", [⟨"Subject", " news"⟩], some (ascii "hi")⟩

private def digestChild : Frame := ⟨[], [], some innerMessage.octets⟩

private def digestFrame : Frame := ⟨ascii "Content-Type: multipart/digest; boundary=D\r\n",
  [⟨"Content-Type", " multipart/digest; boundary=D"⟩],
  some (ascii "--D\r\n\r\nSubject: news\r\n\r\nhi\r\n--D--")⟩

private def outerWire := ascii ("intro\r\n--B\r\nContent-Transfer-Encoding: base64\r\n\r\nQQ==\r\n" ++
  "--B\r\nContent-Type: multipart/digest; boundary=D\r\n\r\n" ++
  "--D\r\n\r\nSubject: news\r\n\r\nhi\r\n--D--\r\n--B--\r\nend")

private def topFrame : Frame := ⟨ascii ("From: a@b\r\nDate: Fri, 21 Nov 1997 09:55:06 -0600\r\n" ++
    "Subject: bundle\r\nMIME-Version: 1.0\r\nContent-Type: multipart/mixed; boundary=B\r\n"),
  [⟨"From", " a@b"⟩, ⟨"Date", " Fri, 21 Nov 1997 09:55:06 -0600"⟩, ⟨"Subject", " bundle"⟩,
   ⟨"MIME-Version", " 1.0"⟩, ⟨"Content-Type", " multipart/mixed; boundary=B"⟩], some outerWire⟩

private def part? (w : Octets) : Option (List Field) := do
  let f ← [leafFrame, digestFrame, digestChild].find? (fun (f : Frame) => f.header == w)
  return f.fields

private def message? : MessageRole → Octets → Option (Frame × String)
  | .top, w => if w == topFrame.octets then some (topFrame, "bundle") else none
  | .embedded, w => if w == innerMessage.octets then some (innerMessage, "news") else none

private def reader : Reader String := { imf := IMF.ofParsers part? message? (· == " <a@b>") }
private def plain : LeafUse := .textPlain "us-ascii"
private def letter : Content String := .leaf plain [65]
private def article : Content String := .encapsulated "news" {} (.leaf plain (ascii "hi"))
private def articles : Content String := .multipart .digest [({}, article)]
private def bundle : Content String := .multipart .mixed [(encoded, letter), (digest, articles)]
private def topHeaders : Headers := { mixed with version := some version10 }

private theorem letter_ok : Body reader .ordinary encoded leafFrame.payload letter :=
  .leaf (k := .base64) (by decide +kernel) (decode?_iff.mp (by decide +kernel))

-- RFC 2046 §§4.1.1–4.1.2 constrain decoded text. Both base64 bodies
-- decode successfully, but only DQo= supplies a canonical US-ASCII leaf.
example : Body reader .ordinary encoded (ascii "Cv8=") (.leaf plain [10, 255]) ∧
    CanonicalText.decodeLeaf? {} reader .ordinary encoded (ascii "Cv8=") = none :=
  ⟨.leaf (k := .base64) (by decide +kernel) (decode?_iff.mp (by decide +kernel)), by decide +kernel⟩
example : Body reader .ordinary encoded (ascii "DQo=") (.leaf plain [13, 10]) ∧
    CanonicalText.Represents {} (effectiveType .ordinary encoded) [13, 10] :=
  CanonicalText.decodeLeaf?_iff.mp (by decide +kernel)

private def textCharset (cs : String) : MediaType := ⟨"text", "plain", [("charset", cs)]⟩
example : ([[], [13, 10], [13, 10, 13, 10, 65], [9, 12, 32, 126]] : List Octets).all
    (CanonicalText.check {} (textCharset "Us-AsCiI")) ∧
    ([[13], [10], [13, 13, 10], [255], [0], [127]] : List Octets).all
    (fun p => !CanonicalText.check {} ⟨"text", "plain", []⟩ p) := by decide +kernel
#guard CanonicalText.check {} ⟨"text", "plain", []⟩ (List.replicate 999 65)

-- No charset inference from bytes, no ambiguous parameter, and no promotion
-- of a digest's message/rfc822 default or a binary media type to text.
example : ([textCharset "UTF-8", textCharset "ASCII",
    ⟨"text", "plain", [("charset", "us-ascii"), ("charset", "us-ascii")]⟩,
    effectiveType .digestPart {}, ⟨"application", "octet-stream", []⟩] : List MediaType).all
    (fun m => !CanonicalText.check {} m [65]) := by decide +kernel

-- Supply an actual whole-payload UTF-8 check. Even a decodable scalar
-- sequence has to pass the MIME line-break rule.
private def utf8 : CanonicalText.Profile where
  otherCharset cs p := cs == "utf-8" && (String.fromUTF8? p.toByteArray).isSome
example : CanonicalText.check utf8 (textCharset "UTF-8") [195, 169, 13, 10] ∧
    !CanonicalText.check utf8 (textCharset "UTF-8") [195] ∧
    !CanonicalText.check utf8 (textCharset "UTF-8") [195, 169, 10] ∧
    !CanonicalText.check utf8 (textCharset "x-unknown") [65] := by decide +kernel

-- A private subtype assigning ESC can use the shared charset and line rules.
private def commands : MediaType := ⟨"text", "x-commands", []⟩
private def agreed : CanonicalText.Profile where
  subtypeCharset? m := if m == commands then some "us-ascii" else none
  extraControl m b := m == commands && b == 27
example : !CanonicalText.check {} commands [27] ∧ CanonicalText.check agreed commands [27] ∧
    !CanonicalText.check agreed (textCharset "us-ascii") [27] ∧
    !CanonicalText.check agreed commands [27, 10] := by decide +kernel

-- RFC 2046 §5.1.1 and RFC 822 §3.3. Bare LF and CR are discarded text
-- under binary transfer. Only CRLF introduces a delimiter line.
private def discardWire := ascii "a\n--B\r\n--B\r\nContent-Transfer-Encoding: base64\r\n\r\nQQ==\r\n--B--\r\nb\rc"
private def discarded : Split := ⟨some (ascii "a\n--B"), [leafFrame.octets], some (ascii "b\rc")⟩

private theorem discard_split : splitMultipart? "B" discardWire = some discarded := by decide +kernel
example : splitMultipart? "B" (ascii "\n\r\n--B\r\n\r\n--B--") = some ⟨some [10], [[]], none⟩ ∧
    splitMultipart? "B" ([128] ++ ascii "\r\n--B\r\nx\r\n--B--") = none ∧
    splitMultipart? "B" (ascii "--B\r\nx\r\n--B--\r\n" ++ [255]) = none := by decide +kernel

example : Body reader .ordinary { mixed with mechanism := some "binary" } discardWire
    (.multipart .mixed [(encoded, letter)]) :=
  .multipart (k := .binary) (boundary := "B") (p := discardWire) (by decide +kernel)
    (decode?_iff.mp (by decide +kernel)) (splitMultipart?_iff.mp discard_split)
    (.cons (f := leafFrame) ⟨⟨rfl, by decide +kernel, by decide⟩, by change part? _ = _; decide +kernel,
      by decide +kernel, by simp [encoded]⟩ letter_ok .nil)

private theorem rejects_outer_transfer {h : Headers} {k : Encoding}
    (hp : plan? reader.policy reader.caps .ordinary h = some (.multipart k .mixed "B"))
    (bad : decode? reader.transfer k discardWire = none) (children : List (Headers × Content String)) :
    ¬ Body reader .ordinary h discardWire (.multipart .mixed children) := by
  intro body
  obtain ⟨_, _, _, _, plan, dec, _⟩ := multipart_iff.mp body
  cases hp.symm.trans plan
  rw [decode?_iff.mpr dec] at bad
  contradiction

example (children : List (Headers × Content String)) :
    ¬ Body reader .ordinary mixed discardWire (.multipart .mixed children) ∧
    ¬ Body reader .ordinary { mixed with mechanism := some "8bit" } discardWire (.multipart .mixed children) :=
  ⟨rejects_outer_transfer (k := .sevenBit) (by decide +kernel) (by decide +kernel) _,
   rejects_outer_transfer (k := .eightBit) (by decide +kernel) (by decide +kernel) _⟩

private theorem news_ok : MessageFrame reader.imf .embedded innerMessage.octets innerMessage "news" {} :=
  ⟨⟨rfl, by decide +kernel, by decide⟩, by change message? _ _ = _; decide +kernel,
    ⟨by decide +kernel, by simp⟩, Or.inl rfl, by decide⟩

private theorem article_ok : Body reader .digestPart {} digestChild.payload article :=
  .encapsulated (k := .sevenBit) (by decide +kernel)
    (decode?_iff.mp (by decide +kernel)) news_ok
    (.leaf (k := .sevenBit) (by decide +kernel) (decode?_iff.mp (by decide +kernel)))

private theorem digest_ok : Body reader .ordinary digest digestFrame.payload articles :=
  .multipart (k := .sevenBit) (boundary := "D") (p := digestFrame.payload)
    (split := ⟨none, [digestChild.octets], none⟩) (by decide +kernel)
    (decode?_iff.mp (by decide +kernel)) (splitMultipart?_iff.mp (by decide +kernel))
    (.cons (f := digestChild) ⟨⟨rfl, by decide, by decide⟩, by change part? _ = _; decide +kernel, by decide +kernel, by simp⟩
      article_ok .nil)

private theorem bundle_ok : Body reader .ordinary topHeaders outerWire bundle :=
  .multipart (k := .sevenBit) (boundary := "B") (p := outerWire)
    (split := ⟨some (ascii "intro"), [leafFrame.octets, digestFrame.octets], some (ascii "end")⟩)
    (by decide +kernel) (decode?_iff.mp (by decide +kernel)) (splitMultipart?_iff.mp (by decide +kernel))
    (.cons (f := leafFrame) ⟨⟨rfl, by decide +kernel, by decide⟩, by change part? _ = _; decide +kernel, by decide +kernel,
      by simp [encoded]⟩ letter_ok
    (.cons (f := digestFrame) ⟨⟨rfl, by decide +kernel, by decide⟩, by change part? _ = _; decide +kernel, by decide +kernel,
      by simp [digest, media]⟩ digest_ok .nil))

private theorem nested_message : MessageEntity reader topFrame.octets "bundle" topHeaders bundle :=
  ⟨topFrame, ⟨⟨rfl, by decide +kernel, by decide⟩, by change message? _ _ = _; decide +kernel, ⟨by decide +kernel,
    by simp [topHeaders, mixed, media]⟩, rfl⟩, bundle_ok⟩

example (v : Content String) : ¬ Body reader .ordinary { mixed with mechanism := some "base64" } outerWire v :=
  rejects_of_plan_none (by decide +kernel)

-- A common outer prefix in a nested delimiter is reserved on the entire
-- physical line. An outer delimiter also remains visible through a truncated
-- inner body: only the independent inner derivation fails.
example : splitMultipart? "B" (ascii "--B\r\n\r\n--B2\r\nx\r\n--B2--\r\n--B--") = none ∧
    splitMultipart? "B" (ascii "--B\r\n\r\n--D\r\nx\r\n--B--") =
      some ⟨none, [ascii "\r\n--D\r\nx"], none⟩ ∧
    splitMultipart? "D" (ascii "--D\r\nx") = none := by decide +kernel

example (imf : IMF String) (m : String) (h : Headers) :
    ¬ MessageFrame imf .embedded (innerMessage.octets ++ [0]) innerMessage m h :=
  fun d => (by decide +kernel : innerMessage.octets ≠ innerMessage.octets ++ [0]) d.1.1

-- The same exact bytes cannot witness a different semantic Subject.
private theorem rejects_wrong_subject : ¬ Body reader .digestPart {} digestChild.payload
    (.encapsulated "other" {} (.leaf plain (ascii "hi"))) := by
  intro d
  obtain ⟨k, p, f, hk, hd, hm, _⟩ := encapsulated_iff.mp d
  have hplan : plan? reader.policy reader.caps .digestPart {} = some (.encapsulated .sevenBit) := by decide +kernel
  cases hplan.symm.trans hk
  obtain ⟨_, rfl⟩ := hd
  have eq := hm.2.1
  change message? .embedded digestChild.payload = some (f, "other") at eq
  have actual : message? .embedded digestChild.payload = some (innerMessage, "news") := by decide +kernel
  exact (by decide : ("news" : String) ≠ "other") (congrArg Prod.snd (Option.some.inj (actual.symm.trans eq)))

example : Body reader .ordinary unknown [0, 255] (.opaque [0, 255]) := .opaque (by decide +kernel)
example : ¬ Body reader .ordinary encoded (ascii "QQ") (.leaf plain [65]) :=
  fun d => (by decide +kernel : decode? .standard .base64 (ascii "QQ") ≠ some [65])
    (decode?_iff.mpr ((leaf_iff (k := .base64) (by decide +kernel)).mp d))

end Silmaril.Formats.Email.Mime.Entity.Examples
