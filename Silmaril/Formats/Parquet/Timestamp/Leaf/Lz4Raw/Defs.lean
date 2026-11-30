module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarDispatch.Defs

/-! Opt-in flat nullable TIMESTAMP with PLAIN data pages and LZ4_RAW chunks. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw

abbrev Selection := { bound : Leaf.Bound // bound.ModernOptional }

/-- Use the modern timestamp binder and require a nullable leaf, even in a schema-only source. -/
def openLeaf (limits : Snapshot.Limits) (input : Bytes) (ordinal : Nat) :
    Except Leaf.Error Selection :=
  match opened : Leaf.openLeaf limits input ordinal with
  | .error cause => .error cause
  | .ok bound =>
    if optional : bound.binding.leaf.repetition = some .optional then
      .ok ⟨bound, optional, limits, input, ordinal, opened⟩
    else .error .schemaLevels

def readGroup (limits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error (Leaf.Slots selection.val) :=
  ScalarDispatch.readGroupWith {} limits selection.val (.lz4RawPlain selection.property) index

def readBound (limits : Leaf.Limits) (selection : Selection) :
    Arrow.Events.EventStream String Events.Cell Events.Error :=
  Events.readBoundWith selection.val (readGroup limits selection)

def readAll (snapshot : Snapshot.Limits) (limits : Leaf.Limits) (input : Bytes) (ordinal : Nat) :
    Arrow.Events.EventStream String Events.Cell Events.Error :=
  match openLeaf snapshot input ordinal with
  | .ok selection => readBound limits selection
  | .error cause => .error (.openFailure cause)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw
