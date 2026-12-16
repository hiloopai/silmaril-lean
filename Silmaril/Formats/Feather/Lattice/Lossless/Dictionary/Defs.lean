module

public import Silmaril.Formats.Feather.V2.Dictionary.Traversal.Defs
public import Silmaril.Formats.Arrow.RowFilter.Defs

/-! Typed observations of the based singleton dictionary file profile.
The [field type](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L494-L531)
describes the decoded value. The normalized dictionary declaration labels
the column, including its physical index nullability, signed ID and ordered flag. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Dictionary

open Silmaril.Relational
open Arrow.Dictionary (Field DeltaFileFooter)
open Arrow.Dictionary.File (BatchError)
open Arrow.Dictionary.Stream (Batch Indices DictionaryValues)
open Arrow.RowFilter (Scalar)
open V2.Dictionary
open Updates (Entry)

abbrev Signature := Scan.Schema Field Arrow.FieldType

def schema (f : Field) : Signature := ⟨1, fun _ => (f, .utf8)⟩

def row (f : Field) (x : Option String) : Scan.Row (schema f) Scalar := fun _ => x

def batch (f : Field) (b : Batch) : Arrow.Events.Batch (schema f) Scalar :=
  AlignedColumns.ofRows (b.values.map (row f))

def flat (bs : List Batch) : DictionaryValues := bs.flatMap (·.values)

inductive Error where
  | opening (cause : Arrow.Dictionary.File.Delta.OpenError)
  | reading (ordinal : Nat) (error : BatchError)
  deriving DecidableEq, Repr

def terminal (ordinal : Nat) : Option BatchError → Arrow.Events.Termination Error
  | none => .eos
  | some e => .readError (.reading ordinal e)

abbrev Trace (f : Field) := Arrow.Events.Trace (schema f) Scalar Error
abbrev Events := Arrow.Events.EventStream Field Scalar Error

def trace (f : Field) (bs : List Batch) (stop : Option BatchError) : Trace f :=
  ⟨bs.map (batch f), terminal bs.length stop⟩

/-- A proof-level view of the existing native result. Only EOS marks a
complete table. A body refusal retains the preceding batches and its ordinal. -/
def events (limits : Arrow.Dictionary.File.Delta.Limits) (input : KBytes) : Events :=
  ((Arrow.Dictionary.File.Delta.readIndex limits input).mapError Error.opening).map fun ix =>
    let out := ix.observe
    ⟨schema ix.footer.field, trace ix.footer.field out.batches out.failure⟩

/-- Unreferenced null entries are harmless. Each live index in this batch
must select a present string to guarantee non-null decoded values. -/
def Referenced (dict : DictionaryValues) (xs : Indices) : Prop :=
  ∀ j, some j ∈ xs → ∃ s, dict[j.toInt.toNat]? = some (some s)

/-- Original opening and body evidence, including all suffix headers even
when the body traversal stops early. No native read result is a premise. -/
inductive Source (limits : Arrow.Dictionary.File.Delta.Limits) (input : KBytes) :
    Field → List Entry → DictionaryValues → List Batch → Option BatchError → Prop where
  | file {foot : DeltaFileFooter} {base adds budget headers left values₀ vs bs stop}
      (w : Framing.FileAt limits input foot)
      (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
        (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
      (records : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
        (.ok (headers, left)))
      (values : Payload.ValuesAt limits.file.ipc input base values₀)
      (more : List.Forall₂ (Payload.ValuesAt limits.file.ipc input) adds vs)
      (bodies : Traversal.Replay limits.file.ipc input foot.field (values₀ ++ vs.flatten) headers bs stop) :
      Source limits input foot.field headers (values₀ ++ vs.flatten) bs stop

end Silmaril.Formats.Feather.Lattice.Lossless.Dictionary
