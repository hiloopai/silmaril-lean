module

public import Silmaril.Formats.Multipart.Defs
public import Silmaril.Formats.JsonLines.Records.Defs
public import Silmaril.Formats.JsonWire.Defs
public import Silmaril.Prelude.Tokens.Defs

/-! The JSON Lines v1 framing and parser convention for multipart pages. -/

@[expose] public section

namespace Silmaril.Formats.Multipart.Jsonl

def formatV1 : VersionedName := ⟨"jsonl", 1⟩

def parserV1 : VersionedName := ⟨"jsonwire.rfc8259.lf", 1⟩

open JsonLines.Records in
/-- Split at LF, dropping the synthetic empty line at EOF. Keep all bytes before each LF. -/
def frames (first : ItemIndex) (start : ByteOffset) (wire : List UInt8) : List Line :=
  (linesLoop wire first.value start.value [] []).filter fun line =>
    line.terminated || !line.content.isEmpty

def plan (limits : Limits) (wire : List UInt8) : Except PlanError (List Group) :=
  Multipart.plan limits <| (frames ⟨0⟩ ⟨0⟩ wire).map fun line =>
    line.content.length + line.terminated.toNat

structure Record where
  item : ItemIndex
  /-- The input passed to the value parser, excluding LF and including any CR. -/
  text : WireSpan
  hasLf : Bool
  value : JsonWire.Ast

inductive ErrorKind where
  | blankLine
  /-- The complete line was rejected by JsonWire, which supplies no in-line offset. -/
  | invalidJson
  deriving DecidableEq, Repr

structure Error where
  kind : ErrorKind
  item : ItemIndex
  text : WireSpan
  deriving DecidableEq, Repr

/-- Decode a page from a line boundary, with its absolute item and byte origins. Returns the
first rejected line's text range. A caller supplies evidence for a page's source boundaries. -/
def parse (first : ItemIndex) (start : ByteOffset) (wire : List UInt8) : Except Error (List Record) :=
  go (frames first start wire) []
where
  go (lines : List JsonLines.Records.Line) (doneRev : List Record) : Except Error (List Record) :=
    match lines with
    | [] => .ok doneRev.reverse
    | line :: rest =>
      let item : ItemIndex := ⟨line.index⟩
      let span : WireSpan := ⟨⟨line.start⟩, line.content.length⟩
      if JsonLines.Records.blank line.content then .error ⟨.blankLine, item, span⟩
      else match JsonWire.parse? (Bytes.ofList line.content) with
        | none => .error ⟨.invalidJson, item, span⟩
        | some value =>
          go rest (⟨item, span, line.terminated, value⟩ :: doneRev)

/-- A local decode witness for the page's embedded bytes. Source concordance is separate. -/
structure Page where
  group : Group
  wire : List UInt8
  records : List Record
  wireSize : wire.length = group.wire.length
  recordCount : records.length = group.itemCount
  decoded : parse group.firstItem group.wire.start wire = .ok records

def Page.tokens (page : Page) : Silmaril.KTokens Record := Silmaril.KTokens.ofList page.records

end Silmaril.Formats.Multipart.Jsonl
