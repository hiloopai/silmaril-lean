module

public import Silmaril.Formats.Category.Parser.Partition.Json
public import Silmaril.Formats.Email.Graded.Defs

/-! # Wire decomposition of an RFC 5322 message and its MIME parts

Framing and MIME transfer decoding use the existing executable readers. Header
values retain folds and their original octets. The outer delimiter owns the CRLF
immediately before it, as in the multipart splitter. Decoded transfer payloads
are observations of encoded spans and do not become primary tokens. -/

public section

namespace Silmaril.Formats.Email.Partition
open IMF.Message Mime
open ParseTree
open Lean (toJson)
open PartitionedParser (Packed)
open CategoryTheory

structure EmailTag where
  info : TagInfo

private def tag (kind name : String) (coverage : Coverage) (attributes : Option Lean.Json := none) : EmailTag :=
  ⟨⟨kind, name, coverage, attributes⟩⟩

def rootTag : EmailTag := tag "message" "Email message" .structural

private def groupTag := tag "group" "Consecutive fields or parts" .structural
private def crlf : List UInt8 := [13, 10]

private def display (bytes : List UInt8) : String :=
  String.fromUTF8! bytes.toByteArray

private def headerValue (f : RawField) : String :=
  (String.fromUTF8? (Eml.unfoldField f.body).toByteArray).getD "<non-UTF-8 value>"

private def fieldName (f : RawField) : String := display f.name

private def fieldTree (f : RawField) : Packed EmailTag :=
  .group (tag "header_field" (fieldName f) .structural) groupTag #[
    pack (tag "field_name" (fieldName f) .decoded) f.name,
    pack (tag "pre_colon_whitespace" "Pre-colon whitespace" .structural) f.beforeColon,
    .leaf (tag "colon" "Colon" .structural) [58],
    pack (tag "field_value" "Value" .decoded) f.body,
    .leaf (tag "crlf" "CRLF" .structural) crlf]

private def headerOverlays (fields : List RawField) (start : Nat) : Array Overlay := Id.run do
  let mut offset := start
  let mut views := #[]
  for f in fields do
    let width := f.wire.length
    views := views.push ⟨"header", fieldName f, ⟨offset, width⟩,
      some (Lean.Json.mkObj [("value", toJson (headerValue f))])⟩
    offset := offset + width
  return views

private def summary (fields : List RawField) : Lean.Json :=
  let keys := ["from", "to", "date", "subject", "message-id", "mime-version", "content-type"]
  Lean.Json.mkObj (keys.filterMap fun key =>
    (fields.find? fun f => (fieldName f).toLower == key).map fun f => (key, toJson (headerValue f)))

private def gradeJson (grade : Retention) : Option Lean.Json :=
  some (Lean.Json.mkObj [
    ("retains_raw_link", toJson grade.retainsRawLink),
    ("retains_parsed", toJson grade.retainsParsed)])

private def observeTransfer (body : List UInt8) (offset : Nat) (label : String)
    (encoding : Transfer.Encoding) : Option (Overlay × Morphism) := do
  let target : GradedParser := ⟨⟨Formats.Bytes, _, fun bytes =>
    Transfer.decode? .standard encoding bytes.toList⟩, .parsed⟩
  let source : GradedParser := ⟨DecoderParser.onSlice target.base some, .parsedPlusRaw⟩
  let arrow : source ⟶ target := ⟨DecoderParser.toSlice target.base some,
    (by decide : Retention.parsed ≤ Retention.parsedPlusRaw)⟩
  let bytes ← arrow.hom.transport (Formats.Bytes.ofList body)
  let parsed ← target.base.parse bytes
  let output := arrow.hom.project parsed
  let span := ⟨offset, body.length⟩
  let view := ⟨"transfer_payload", label, span,
    some (Lean.Json.mkObj [("encoding", toJson label), ("decoded_size", toJson output.length)])⟩
  return (view, ⟨"PartBody", "TransferDecoded", "Graded DecoderParser", span, label, gradeJson target.grade⟩)

private def boundaryOffsets (boundary : String) (wire : List UInt8) : Array (Nat × Nat) := Id.run do
  let dash := [45, 45] ++ boundary.toUTF8.data.toList
  let mut pos := 0
  let mut offsets := #[]
  for line in Transfer.physicalLines wire do
    match Entity.marker dash line with
    | .openPart => offsets := offsets.push (pos, pos + line.length + 2)
    | .close =>
      return offsets.push (pos, min wire.length (pos + line.length + 2))
    | _ => pure ()
    pos := pos + line.length + 2
  return offsets

private def disposition (fields : List RawField) : Option String :=
  (fields.find? fun f => (fieldName f).toLower == "content-disposition").map headerValue

private def bodyBytes (frame : Frame) : List UInt8 := frame.body.getD []

/-- The depth limit bounds recursion on untrusted input. Every nested entity must
also consume precisely the part returned by the enclosing MIME boundary parser. -/
private def entity (fuel : Nat) (input : Formats.Bytes) (base : Nat) (part : Bool)
    (frame : Frame) (process : ProcessDiagram) (inputId : Nat) :
      Option (Packed EmailTag × Details × ProcessDiagram) := do
  let fuel + 1 := fuel | none
  if !part then guard (!frame.fields.isEmpty)
  let headers ← frame.fields.mapM Eml.mimeField?
  let mime ← Entity.headers? (if part then .part else .message) headers true
  let encoding ← Transfer.Encoding.ofField? mime.mechanism
  let headerTree := Packed.group
    (tag (if part then "part_headers" else "header_block") "Headers" .structural)
    groupTag (frame.fields.map fieldTree).toArray
  let (_, headerEdge) ← observe input base ⟨0, headerTree.width⟩
    (if part then "MimePart" else "Email") "HeaderBlock" "Read RFC 5322 fields"
    (fun b => IMF.Wire.scan b.toList)
  let wire := bodyBytes frame
  let separator := if frame.body.isSome then crlf else []
  let bodyStart := headerTree.width + separator.length
  let bodyBase := base + bodyStart
  let bodySource := if part then "PartBody" else "BodySlice"
  let mut out : Details := {
    views := headerOverlays frame.fields base
    morphisms := #[headerEdge]
    header := if part then none else some (summary frame.fields)
  }
  if frame.body.isSome then
    let (_, edge) ← observe input base ⟨bodyStart, wire.length⟩
      (if part then "MimePart" else "Email") bodySource "Select original body bytes" some
    out := { out with morphisms := out.morphisms.push edge }
  let frameSpan : Silmaril.Span := ⟨base, input.length⟩
  let bodySpan : Silmaril.Span := ⟨bodyBase, wire.length⟩
  let mut diagram := process
  let mut headerId := inputId
  let mut bodyId := inputId
  if frame.body.isSome then
    let (next, ports) := diagram.emit .split "RFC 5322 · separator CRLF on HeaderWire"
      "RFC 5322 frame split" frameSpan #[inputId]
      #[⟨"HeaderWire", ⟨base, bodyStart⟩, "bytes", none⟩,
        ⟨bodySource, bodySpan, "bytes", none⟩]
    diagram := next
    headerId ← ports[0]?
    bodyId ← ports[1]?
  diagram := (diagram.unary headerEdge.kind headerEdge.label headerId
    ⟨"HeaderBlock", headerEdge.span, "bytes", none⟩).1
  let mut bodyChildren := #[]
  if let some media := mime.media then
    guard (Entity.labelAllowed media encoding)
    if media.major == "multipart" then
      let some boundary ← media.param? "boundary" | none
      let bodyInput := Formats.Bytes.ofList wire
      let (split, edge) ← observe bodyInput bodyBase ⟨0, wire.length⟩
        bodySource "MultipartMime" boundary (fun b => Entity.splitMultipart? boundary b.toList)
      out := { out with morphisms := out.morphisms.push edge }
      let offsets := boundaryOffsets boundary wire
      guard (offsets.size == split.parts.length + 1)
      let (next, multipartId) := diagram.unary edge.kind boundary bodyId
        ⟨"MultipartMime", bodySpan, "bytes", none⟩
      let mut ports : Array Wire := #[]
      let mut partSlots := #[]
      let mut stop := 0
      for (rawPart, i) in split.parts.zipIdx do
        let (_, start) ← offsets[i]?
        if stop < start then
          ports := ports.push ⟨"MIME framing", ⟨bodyBase + stop, start - stop⟩, "framing", none⟩
        partSlots := partSlots.push ports.size
        ports := ports.push ⟨s!"MimePart {i + 1}", ⟨bodyBase + start, rawPart.length⟩, "bytes", none⟩
        stop := start + rawPart.length
      if stop < wire.length then
        ports := ports.push ⟨"Closing delimiter and epilogue",
          ⟨bodyBase + stop, wire.length - stop⟩, "framing", none⟩
      let (next, ids) := next.emit .split "MIME" "MIME boundary split" bodySpan #[multipartId] ports
      diagram := next
      let preamble := split.preamble.getD []
      let mut children := #[pack (tag "preamble" "Preamble" .opaque) preamble]
      let mut pos := preamble.length
      for (rawPart, i) in split.parts.zipIdx do
        let (_, start) ← offsets[i]?
        let payload := Formats.Bytes.ofList rawPart
        let (selected, partEdge) ← observe bodyInput bodyBase ⟨start, rawPart.length⟩
          "MultipartMime" "MimePart" s!"Part {i + 1}" some
        guard (selected == payload)
        let subframe ← IMF.Wire.scan selected.toList
        let slot ← partSlots[i]?
        let id ← ids[slot]?
        let (tree, details, next) ← entity fuel selected (bodyBase + start) true subframe diagram id
        diagram := next
        let markerBytes := (wire.drop pos).take (start - pos)
        children := children.push (pack (tag "boundary" boundary .structural) markerBytes)
        children := children.push tree
        out := { out with
          views := out.views ++ details.views
          morphisms := (out.morphisms.push partEdge) ++ details.morphisms }
        pos := start + rawPart.length
      let epilogue := split.epilogue.getD []
      let closing := (wire.drop pos).take (wire.length - epilogue.length - pos)
      children := children.push (pack (tag "boundary" (boundary ++ " closing") .structural) closing)
      children := children.push (pack (tag "epilogue" "Epilogue" .opaque) epilogue)
      bodyChildren := #[.group (tag "multipart_mime" s!"multipart/{media.minor}" .structural) groupTag children]
  if bodyChildren.isEmpty && frame.body.isSome then
    if let some media := mime.media then
      let nested := media.major == "message" && ["rfc822", "global"].contains media.minor
      if nested && (encoding == .sevenBit || encoding == .eightBit || encoding == .binary) then
        let content := Formats.Bytes.ofList wire
        if let some subframe := IMF.Wire.scan content.toList then
          let label := s!"message/{media.minor}"
          let (next, emailId) := diagram.unary "DecoderParser" label bodyId
            ⟨"Email", bodySpan, "bytes", none⟩
          if let some (tree, details, next) := entity fuel content bodyBase false subframe next emailId then
            diagram := next
            bodyChildren := #[tree]
            out := { out with
              views := out.views ++ details.views
              morphisms := (out.morphisms.push ⟨bodySource, "Email", "DecoderParser",
                bodySpan, label, none⟩) ++ details.morphisms }
  if bodyChildren.isEmpty then
    let label := mime.mechanism.getD "Body bytes"
    let mut coverage := Coverage.opaque
    if encoding == .base64 || encoding == .quotedPrintable then
      let (view, edge) ← observeTransfer wire bodyBase label encoding
      out := { out with views := out.views.push view, morphisms := out.morphisms.push edge }
      if frame.body.isSome then
        let (next, ports) := diagram.emit .morphism edge.kind label edge.span #[bodyId]
          #[⟨"TransferDecoded", edge.span, "decoded", edge.retention⟩,
            ⟨"RawLink", edge.span, "dropped", gradeJson .rawLink⟩] edge.retention
        let rawId ← ports[1]?
        diagram := (next.emit .discard "Graded DecoderParser" "Drop raw link · parsedPlusRaw → parsed"
          edge.span #[rawId] #[] edge.retention).1
      coverage := .decoded
    let media := (mime.media.map fun m => s!"{m.major}/{m.minor}").getD "text/plain"
    let attachment := (disposition frame.fields).any fun s =>
      "attachment".isPrefixOf s.trimAscii.toString.toLower
    let attributes := Lean.Json.mkObj [("content_type", toJson media),
      ("encoding", toJson (mime.mechanism.getD "7bit")), ("attachment", toJson attachment)]
    bodyChildren := #[pack (tag "payload" label coverage (some attributes)) wire]
  if part then
    let media := mime.media.map fun m => s!"{m.major}/{m.minor}"
    let disp := disposition frame.fields
    let kind := if disp.any (fun s => "attachment".isPrefixOf s.trimAscii.toString.toLower)
      then "attachment" else "mime_part"
    out := { out with views := out.views.push ⟨kind, media.getD "MIME part", ⟨base, input.length⟩,
      some (Lean.Json.mkObj (optional "content_type" (media.map toJson) ++
        optional "disposition" (disp.map toJson)))⟩ }
  let body := Packed.group (tag (if part then "part_body" else "body") "Body" .structural)
    groupTag bodyChildren
  let root := if part then tag "mime_part" "MIME part" .structural else rootTag
  return (.group root groupTag #[headerTree,
    .leaf (tag "header_body_separator" "Header / body separator" .structural) separator, body], out, diagram)

private def provenance (size : Nat) (plain : Bool) : Array Lean.Json :=
  let file := "Silmaril/Formats/Email/Partition/Thms.lean"
  let axioms := ["propext", "Classical.choice", "Quot.sound"]
  let whole := [⟨0, size⟩]
  let entries := #[
    theoremJson "Silmaril.Formats.Email.Partition.decode_lossless" "parses" none whole axioms
      "PartitionedParser.checked decode bytes = some ast → Bytes.ofList ast.1.tree.bytes = bytes"
      file 18,
    theoremJson "Silmaril.Formats.Email.Partition.decode_scan" "contract" (some "RFC 5322 frame")
      whole axioms
      "decode bytes = some ast → ∃ frame, IMF.Wire.scan bytes.toList = some frame ∧ frame.wire = bytes.toList"
      file 24]
  if plain then entries.push (theoremJson "Silmaril.Formats.Email.Eml.Plain.parse_sound" "contract"
    (some "Strict plain email") whole axioms "Plain.parse? src = some r → Reads {} src.data.toList (.plain r)"
    "Silmaril/Formats/Email/Eml/Thms.lean" 14)
  else entries

def decodeScanned (input : Formats.Bytes) (frame : Frame) : Option (Packed EmailTag × Details) := do
  let diagram := ProcessDiagram.start "Graded Retention DecoderParser"
    ⟨"Email", ⟨0, input.length⟩, "bytes", none⟩
  let (tree, details, diagram) ← entity 64 input 0 false frame diagram 0
  let plain := (Eml.Plain.parse? input.data).isSome
  let header := details.header.map fun h => h.setObjVal! "plain_verified" (toJson plain)
  pure (tree, { details with header, theorems := provenance input.length plain, processDiagram := some diagram })

/-- Run the wire scanner and retain its exact framing in the exported tree. -/
@[expose] def decode (input : Formats.Bytes) : Option (Packed EmailTag × Details) :=
  (IMF.Wire.scan input.toList).bind (decodeScanned input)

/-- A first RFC 5322 field with its exact colon can identify an extensionless message. -/
def hasHeaderPrefix (input : Formats.Bytes) : Bool :=
  (IMF.Wire.firstField? (input.toList.takeWhile (· != 13))).isSome

end Silmaril.Formats.Email.Partition
