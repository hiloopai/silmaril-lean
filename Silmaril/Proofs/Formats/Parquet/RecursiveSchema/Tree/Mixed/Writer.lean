module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer

open Silmaril.Formats.Parquet
open RecursiveSchema.Tree (LeafPlan)
open RecursiveSchema.Tree.Mixed (Kind)
open RecursiveSchema.Tree.Mixed.Rows (Payload)
open RecursiveSchema.Tree.Mixed.Writer
open RecursiveSchema.Repeated.Chunk.Writer (encodeSection)
open RecursiveSchema.ListPath.Rows (Atom)

private theorem boolean_values {atoms : List (Atom Payload)}
    (checked : atoms.all (fun atom => (atom.word.map (values .boolean).accepts).getD true) = true) :
    (booleanValues (atoms.filterMap (·.word))).map Payload.boolean = atoms.filterMap (·.word) := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih =>
    obtain ⟨accepted, tail⟩ := Bool.and_eq_true_iff.mp checked
    cases word : atom.word with
    | none => simpa [word] using ih tail
    | some value =>
      cases value with
      | boolean bit =>
        simp only [List.filterMap_cons, word, booleanValues, List.map_cons,
          List.cons.injEq, true_and] at *
        exact ih tail
      | signed word =>
        simp [word, values] at accepted

public theorem boolean_column {limits : Limits} {checksum : Bool} {leaf : LeafPlan Kind}
    {offset : Nat} {atoms : List (Atom Payload)} {column : RecursiveSchema.Tree.Writer.WrittenColumn Kind}
    (wire : RecursiveSchema.Tree.Writer.ColumnWireFor encoding limits checksum leaf offset atoms column)
    (typed : leaf.path.kind = .boolean) :
    let bits := booleanValues (atoms.filterMap (·.word))
    column.index.metadata.metadata.physicalType = .boolean ∧
      bits.map Payload.boolean = atoms.filterMap (·.word) ∧
      column.page.body =
        ((encodeSection (repetitions leaf) (atoms.map (·.repetition))).append
          (encodeSection (definitions leaf) (atoms.map (·.definition)))).append
          (Plain.encodeBoolean bits) := by
  have accepted := wire.valuesFit
  change atoms.all (fun atom => (atom.word.map (values leaf.path.kind).accepts).getD true) = true at accepted
  rw [typed] at accepted
  refine ⟨?_, boolean_values accepted, ?_⟩
  · rw [wire.index]
    simp [RecursiveSchema.Repeated.Writer.Schema.ColumnIndex.metadata, typed]
    rfl
  · rw [wire.frame.body]
    simp [RecursiveSchema.ListPath.Writer.bodyFor, encoding, typed, values]

public theorem emit_wire {limits : Limits} {input : Input} {out : Output}
    (written : emit limits input = .ok out) :
    ∃ groups, Construction limits input out groups ∧ Readback limits input out groups := by
  unfold emit at written
  cases emitted : emitChecked limits input with
  | error cause => simp [emitted, Except.map] at written
  | ok checked =>
    simp [emitted, Except.map] at written
    subst out
    exact ⟨checked.built.groups, checked.built.construction, checked.readback⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer
