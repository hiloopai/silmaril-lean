module

public import Lean.Data.Json
public import Silmaril.Prelude.Span.Defs

/-! File spans on process wires denote the original byte carrier of an observation,
including when the value on the wire has been decoded. Box ports are ordered. -/

public section

namespace Silmaril.Formats.ParseTree
open Lean (Json toJson)

inductive ProcessOp where
  | split | copy | morphism | discard

def ProcessOp.label : ProcessOp → String
  | .split => "split"
  | .copy => "copy"
  | .morphism => "morphism"
  | .discard => "discard"

structure Wire where
  object : String
  span : Span.Absolute
  kind : String := "bytes"
  retention : Option Json := none

structure ProcessBox where
  op : ProcessOp
  kind : String
  label : String
  inputs : Array Nat
  outputs : Array Nat
  span : Span.Absolute
  retention : Option Json := none

structure ProcessDiagram where
  category : String
  inputs : Array Nat
  wires : Array Wire
  boxes : Array ProcessBox := #[]

namespace ProcessDiagram

def start (category : String) (input : Wire) : ProcessDiagram :=
  ⟨category, #[0], #[input], #[]⟩

/-- Allocate fresh wire IDs for the ordered outputs of a box. The caller moves
each input ID to at most one consumer. -/
def emit (d : ProcessDiagram) (op : ProcessOp) (kind label : String) (span : Span.Absolute)
    (inputs : Array Nat) (outputs : Array Wire) (retention : Option Json := none) :
    ProcessDiagram × Array Nat :=
  let ids := (Array.range outputs.size).map (d.wires.size + ·)
  let box := ⟨op, kind, label, inputs, ids, span, retention⟩
  ({ d with wires := d.wires ++ outputs, boxes := d.boxes.push box }, ids)

def unary (d : ProcessDiagram) (kind label : String) (input : Nat) (output : Wire) :
    ProcessDiagram × Nat :=
  ((d.emit .morphism kind label output.span #[input] #[output] output.retention).1, d.wires.size)

private def wireId (n : Nat) : String := s!"w{n}"
private def wireIds (a : Array Nat) : Json := toJson (a.map wireId)

private def locations (span : Span.Absolute) : List (String × Json) :=
  [("offset", toJson span.start), ("length", toJson span.length)]

private def grade (retention : Option Json) : List (String × Json) :=
  retention.toList.map fun j => ("retention", j)

private def sinks (d : ProcessDiagram) : Array Nat := Id.run do
  let mut used := Array.replicate d.wires.size false
  for box in d.boxes do
    for i in box.inputs do
      used := used.set! i true
  return (Array.range d.wires.size).filter fun i => !used[i]!

-- The category label describes the parser squares used by the producer.
def json (d : ProcessDiagram) : Json :=
  Json.mkObj [
    ("category", toJson d.category), ("monoidal", toJson "SymmetricMonoidal + CopyDelete"),
    ("inputs", wireIds d.inputs), ("outputs", wireIds d.sinks),
    ("wires", .arr (d.wires.mapIdx fun i w => Json.mkObj ([
      ("id", toJson (wireId i)), ("object", toJson w.object), ("kind", toJson w.kind)] ++
      locations w.span ++ grade w.retention))),
    ("boxes", .arr (d.boxes.mapIdx fun i b => Json.mkObj ([
      ("id", toJson s!"b{i}"), ("op", toJson b.op.label), ("kind", toJson b.kind),
      ("label", toJson b.label), ("inputs", wireIds b.inputs), ("outputs", wireIds b.outputs)] ++
      locations b.span ++ grade b.retention)))]
end ProcessDiagram

end Silmaril.Formats.ParseTree
