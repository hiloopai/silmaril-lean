module

public import Silmaril.Formats.Category.Parser.Partition.Process.Defs
public import Silmaril.Formats.Category.Parser.Partition.Defs

/-! The parse-tree sidecar uses file offsets throughout. Overlays refer to the original
wire and may overlap. Node IDs and token indices are zero-based in depth-first order. -/

@[expose] public section

namespace Silmaril.Formats.ParseTree
open Lean (Json toJson)
open PartitionedParser (Packed)

inductive Coverage where
  | decoded | structural | zeroPad | nonzeroGap | opaque
  deriving BEq

def Coverage.label : Coverage → String
  | .decoded => "decoded"
  | .structural => "structural"
  | .zeroPad => "zero_pad"
  | .nonzeroGap => "nonzero_gap"
  | .opaque => "opaque"

structure TagInfo where
  kind : String
  name : String
  coverage : Coverage
  attributes : Option Json := none

structure Overlay where
  kind : String
  name : String
  span : Span.Absolute
  attributes : Option Json := none

structure Morphism where
  source : String
  target : String
  kind : String
  span : Span.Absolute
  label : String
  retention : Option Json := none

structure Details where
  views : Array Overlay := #[]
  morphisms : Array Morphism := #[]
  header : Option Json := none
  theorems : Array Json := #[]
  processDiagram : Option ProcessDiagram := none

def spanFields (s : Span.Absolute) : List (String × Json) :=
  [("offset", toJson s.start), ("length", toJson s.length)]

def optional (key : String) (value : Option Json) : List (String × Json) :=
  value.toList.map fun j => (key, j)

def TagInfo.fields (tag : TagInfo) : List (String × Json) :=
  [("kind", toJson tag.kind), ("name", toJson tag.name), ("coverage", toJson tag.coverage.label)] ++
    optional "meta" tag.attributes

def Overlay.json (v : Overlay) : Json :=
  Json.mkObj ([("kind", toJson v.kind), ("name", toJson v.name)] ++ spanFields v.span ++
    optional "meta" v.attributes)

def Morphism.json (m : Morphism) : Json :=
  Json.mkObj ([("source", toJson m.source), ("target", toJson m.target), ("kind", toJson m.kind),
    ("label", toJson m.label)] ++ spanFields m.span ++ optional "retention" m.retention)

/-- Provenance for a kernel-checked declaration whose contract applies at these file windows. -/
def theoremJson (decl kind : String) (part : Option String) (windows : List Span.Absolute)
    (axioms : List String) (statement file : String) (line : Nat) : Json :=
  Json.mkObj [
    ("decl", toJson decl), ("kind", toJson kind), ("part", toJson part),
    ("windows", toJson (windows.map fun s => #[s.start, s.length])),
    ("axioms", toJson axioms), ("kernelOnly", toJson true), ("statement", toJson statement),
    ("line", toJson line), ("file", toJson file), ("status", toJson "proved")]

structure Traversal where
  tokens : Array Json := #[]
  nodes : Array Json := #[]
  coverage : Array (Span.Absolute × Coverage) := #[]

def Traversal.addCoverage (s : Traversal) (span : Span.Absolute) (kind : Coverage) : Traversal :=
  match s.coverage.back? with
  | some (last, k) =>
    if k == kind then
      { s with coverage := s.coverage.pop.push (⟨last.start, last.length + span.length⟩, k) }
    else { s with coverage := s.coverage.push (span, kind) }
  | none => { s with coverage := #[(span, kind)] }

def nodeJson (tag : TagInfo) (span : Span.Absolute) (id : Nat) (parent : Option Nat)
    (first count : Nat) : Json :=
  Json.mkObj (tag.fields ++ spanFields span ++ [("id", toJson id), ("parent", toJson parent),
    ("first_token", toJson first), ("token_count", toJson count)])

/-- Every positive-width leaf emits one token. Branch offsets are forced by the
length indices, and the untagged empty constructor emits nothing. -/
def traverse {Tag : Type} (render : Tag → TagInfo) :
    {n : Nat} → TBytes Tag n → Nat → Option Nat → Traversal → Traversal
  | _, .empty, _, _, s => s
  | _, .leaf tag width _ _, off, parent, s =>
    let info := render tag
    let span := ⟨off, width⟩
    let id := s.nodes.size
    let first := s.tokens.size
    let s := { s with
      tokens := s.tokens.push (Json.mkObj (info.fields ++ spanFields span ++ [("node", toJson id)]))
      nodes := s.nodes.push (nodeJson info span id parent first 1) }
    s.addCoverage span info.coverage
  | _, .node (m := m) (n := n) tag l r, off, parent, s =>
    let id := s.nodes.size
    let first := s.tokens.size
    let s := { s with nodes := s.nodes.push .null }
    let s := traverse render l off (some id) s
    let s := traverse render r (off + m) (some id) s
    let node := nodeJson (render tag) ⟨off, m + n⟩ id parent first (s.tokens.size - first)
    { s with nodes := s.nodes.set! id node }

/-- Only successful byte-exact parses are published. -/
def exportTree {Tag : Type} (render : Tag → TagInfo) (format path : String) (bytes : Bytes)
    (result : {t : TBytes Tag bytes.length // t.bytes = bytes.toList})
    (details : Details) (sha256 : Option String := none) : Json :=
  let s := traverse render result.val 0 none {}
  Json.mkObj ([
    ("schema", toJson "silmaril.parse-tree.v1"), ("format", toJson format),
    ("file", Json.mkObj ([("path", toJson path), ("size", toJson bytes.length)] ++
      optional "sha256" (sha256.map toJson))),
    ("byte_exact", toJson true), ("tokens", .arr s.tokens), ("cst_nodes", .arr s.nodes),
    ("views", .arr (details.views.map Overlay.json)), ("morphisms", .arr (details.morphisms.map Morphism.json)),
    ("coverage", .arr (s.coverage.map fun (span, k) =>
      Json.mkObj (spanFields span ++ [("kind", toJson k.label)])))] ++
    optional "header" details.header ++ optional "process_diagram" (details.processDiagram.map ProcessDiagram.json) ++
    optional "theorems"
      (if details.theorems.isEmpty then none else some (.arr details.theorems)))

/-- Run a slice decoder in the coordinates of the parent. The reported arrow is the
successful DecoderParser.toSlice square, with the target parse as its projection. -/
def observe {A : Type} (input : Bytes) (base : Nat) (span : Span.Absolute)
    (source target label : String) (decode : Bytes → Option A) : Option (A × Morphism) := do
  let transport (bytes : Bytes) : Option Bytes := do
    guard (span.stop ≤ bytes.length)
    return ⟨bytes.data.extract span.start span.stop⟩
  let decoder : DecoderParser := ⟨Bytes, A, decode⟩
  let arrow := DecoderParser.toSlice decoder transport
  let slice ← arrow.transport input
  let parsed ← decoder.parse slice
  return (arrow.project parsed, ⟨source, target, "DecoderParser", ⟨base + span.start, span.length⟩,
    label, none⟩)

/-- Pack large opaque ranges in bounded leaves to keep packed integer arithmetic small. -/
def pack {Tag : Type} (tag : Tag) (wire : List UInt8) : Packed Tag :=
  if wire.length ≤ 256 then .leaf tag wire
  else .group tag tag (chunks wire.length wire #[])
where
  chunks : Nat → List UInt8 → Array (Packed Tag) → Array (Packed Tag)
    | 0, _, acc => acc
    | _ + 1, [], acc => acc
    | fuel + 1, xs, acc => chunks fuel (xs.drop 256) (acc.push (.leaf tag (xs.take 256)))

end Silmaril.Formats.ParseTree
