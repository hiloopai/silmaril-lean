module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Defs

/-! Reusable validated footer bounds for the mixed UTF-8/Int32 logical reader. -/

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning

open Silmaril.Relational
open Footer.Statistics.Int32 (Bounds)
open Snapshot.FlatInt32.Pruning (Comparison Query)

inductive Error where
  | source (cause : FlatProjection.Events.Error)
  | timestamp (position : Nat)
  | position (requested width : Nat)
  | nonInt32 (position : Nat)
  | boundsViolation (group : Nat) (bounds : Bounds)
  deriving DecidableEq, Repr

namespace Internal

@[expose] def CellFits (bounds : Bounds) : Option Arrow.Value → Prop
  | none => True
  | some (.int32 value) => bounds.Contains value
  | some (.utf8 _) => False

instance (bounds : Bounds) (cell : Option Arrow.Value) : Decidable (CellFits bounds cell) := by
  cases cell with
  | none => exact isTrue trivial
  | some value =>
    cases value <;> unfold CellFits Bounds.Contains <;> infer_instance

@[expose] def Covers {schema : ParquetSchema} (binding : Logical.Binding schema) (column : Fin schema.width)
    (bounds : Bounds) (batch : Scan.Columns schema FlatProjection.Events.Cell) : Prop :=
  ∀ cell ∈ (binding.batch batch).values column, CellFits bounds cell

instance {schema : ParquetSchema} (binding : Logical.Binding schema) (column : Fin schema.width)
    (bounds : Bounds) (batch : Scan.Columns schema FlatProjection.Events.Cell) :
    Decidable (Covers binding column bounds batch) := by
  unfold Covers
  infer_instance

def Certified (native : FlatProjection.Events.Checked) (limits : FlatProjection.Events.Limits)
    (binding : Logical.Binding native.schema) (column : Fin native.width) (bounds : Array (Option Bounds))
    (group : Nat) : Prop :=
  ∀ bound, bounds[group]? = some (some bound) →
    ∃ batch, native.readGroup limits group = .ok batch ∧ Covers binding column bound batch

def certifyGroup (native : FlatProjection.Events.Checked) (limits : FlatProjection.Events.Limits)
    (binding : Logical.Binding native.schema) (column : Fin native.width) (bounds : Array (Option Bounds))
    (group : Nat) : Except Error (PLift (Certified native limits binding column bounds group)) :=
  match found : bounds[group]? with
  | none => .ok ⟨fun _ present => by simp [found] at present⟩
  | some none => .ok ⟨fun _ present => by simp [found] at present⟩
  | some (some bound) =>
    match decoded : native.readGroup limits group with
    | .error cause => .error (.source cause)
    | .ok batch =>
      if covers : Covers binding column bound batch then
        .ok ⟨fun other present => by
          have same : other = bound := Option.some.inj (Option.some.inj (present.symm.trans found))
          exact ⟨batch, decoded, same.symm ▸ covers⟩⟩
      else .error (.boundsViolation group bound)

def certifyGroups (native : FlatProjection.Events.Checked) (limits : FlatProjection.Events.Limits)
    (binding : Logical.Binding native.schema) (column : Fin native.width) (bounds : Array (Option Bounds)) :
    (groups : List Nat) → Except Error
      (PLift (∀ group ∈ groups, Certified native limits binding column bounds group))
  | [] => .ok ⟨fun _ impossible => False.elim (List.not_mem_nil impossible)⟩
  | group :: rest => do
    let current ← certifyGroup native limits binding column bounds group
    let tail ← certifyGroups native limits binding column bounds rest
    return ⟨fun i mem => (List.mem_cons.mp mem).elim (· ▸ current.down) (tail.down i)⟩

end Internal

/-- The private certificate fixes the byte snapshot, mixed decoder limits,
selected leaf ordinals and predicate position. It stores bounds and proofs;
decoded admission batches are released. -/
structure Checked (limits : FlatProjection.Events.Limits) (input : Bytes)
    (ordinals : Array Nat) (position : Nat) where
  private mk ::
  private native : FlatProjection.Events.Checked
  private opened : FlatProjection.Events.openFile limits input ordinals = .ok native
  private binding : Logical.Binding native.schema
  private admitted : Logical.bind native.schema = .ok binding
  private column : Fin native.width
  private atPosition : column.val = position
  private bounds : Array (Option Bounds)
  private certified : ∀ group ∈ native.indices, Internal.Certified native limits binding column bounds group

/-- Open under the native mixed-reader limits. For each usable footer bound,
decode the entire selected group successfully and check its predicate column.
An unusable or missing bound leaves its group on the ordinary read path. -/
def validate (limits : FlatProjection.Events.Limits) (input : Bytes) (ordinals : Array Nat)
    (position : Nat) : Except Error (Checked limits input ordinals position) :=
  match opened : FlatProjection.Events.openFile limits input ordinals with
  | .error cause => .error (.source cause)
  | .ok native =>
    if inside : position < native.width then
      let column : Fin native.width := ⟨position, inside⟩
      match admitted : Logical.bind native.schema with
      | .error bad => .error (.timestamp bad)
      | .ok binding =>
        if (binding.schema.kind column).2 = .int32 then
          let bounds := Footer.Statistics.Int32.read limits.primitive.column.snapshot.footer
            native.snapshot (native.bindings column).ordinal
          (Internal.certifyGroups native limits binding column bounds native.indices).map fun result =>
            ⟨native, opened, binding, admitted, column, rfl, bounds, result.down⟩
        else .error (.nonInt32 position)
    else .error (.position position native.width)

variable {limits : FlatProjection.Events.Limits} {input : Bytes} {ordinals : Array Nat} {position : Nat}

/-- Original ordinals whose bounds admission decoded. -/
def Checked.validatedGroups (checked : Checked limits input ordinals position) : List Nat :=
  checked.native.indices.filter fun group => (checked.bounds[group]?.join).isSome

/-- Original ordinals the query will visit in order if it reaches EOS. -/
def Checked.retainedGroups (checked : Checked limits input ordinals position)
    (comparison : Comparison) (value : Int32) : List Nat :=
  checked.native.indices.filter ((Query.mk position comparison value).keep checked.bounds)

/-- Visit the retained groups with the original decoder, then run the shared
row predicate and ordered projection. Admission costs have already been paid. -/
def Checked.scan {Cause : Type} (checked : Checked limits input ordinals position)
    (comparison : Comparison) (value : Int32) (selection : (s : Schema) → Scan.Projection s) : Stream Cause :=
  let trace := checked.native.traceGroups limits (checked.retainedGroups comparison value)
  scanInt32 (ofParquet (.ok ⟨checked.native.schema, trace⟩)) ⟨position, comparison, value⟩ selection

end Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning
