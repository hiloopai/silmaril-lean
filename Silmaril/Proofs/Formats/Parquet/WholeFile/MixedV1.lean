module

public import Silmaril.Formats.Parquet.WholeFile.MixedV1.Defs
import Silmaril.Formats.Parquet.WholeFile.Thms
import Std.Data.HashSet.Lemmas
import Mathlib.Data.List.Forall2
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatPage.Defs
import all Silmaril.Formats.Parquet.FlatScan.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.Footer.Defs
import all Silmaril.Formats.Parquet.Footer.Framing.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Hybrid.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.Page.Checksum.Defs
import all Silmaril.Formats.Parquet.Page.Checksum.Scan.Defs
import all Silmaril.Formats.Parquet.Page.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.Parquet.Payload.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs
import all Silmaril.Formats.Parquet.Plain.Defs
import all Silmaril.Formats.Parquet.ScalarPage.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.ThriftCompact.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Kernel-checked validity of the `mixed-v1.parquet` fixture under the fixed
two-leaf ordered PLAIN relation `WholeFile.valid`.

The kernel cannot reduce `String.hash`, so it cannot run the footer schema
check's sibling-name `Std.HashSet String`. `schemaLeavesWith_eq` proves that
check equal, for every input, to a reference keeping the names in a list. The
fixture proof rewrites only that function and then runs the unmodified decoder
on the exact bytes with `decide +kernel`. The `import all`s expose the bodies
that reduction unfolds. -/

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.MixedV1

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Footer

/-- `Footer.SchemaGroup` with its sibling-name set as a list. -/
private structure ListGroup where
  pathRev : List (Nat × String)
  remaining : Nat
  names : List String

private def listGo {α : Type} (project : List (Nat × String) → PhysicalType → α) (maxDepth : Nat)
    (nodes : List SchemaElement) (ordinal : Nat) (groups : List ListGroup)
    (leaves : List α) : Except ValidationError (List α) := do
  let groups := groups.dropWhile (·.remaining == 0)
  match nodes, groups with
  | [], [] => pure leaves.reverse
  | node :: nodes, parent :: ancestors =>
    if parent.names.contains node.name || node.repetition.isNone then throw .schema
    if maxDepth ≤ groups.length then throw .schemaDepth
    let path := (ordinal, node.name) :: parent.pathRev
    let parent := { parent with remaining := parent.remaining - 1, names := node.name :: parent.names }
    let groups := parent :: ancestors
    match node.physicalType with
    | some type =>
      if node.numChildren.getD 0 ≠ 0 || (type == .fixedLenByteArray && node.typeLength.getD 0 ≤ 0) then
        throw .schema
      listGo project maxDepth nodes (ordinal + 1) groups (project path.reverse type :: leaves)
    | none =>
      let count := node.numChildren.getD 0
      if count ≤ 0 || node.typeLength.isSome then throw .schema
      listGo project maxDepth nodes (ordinal + 1) (⟨path, count.toNat, []⟩ :: groups) leaves
  | _, _ => throw .schema

private def Agree (group : SchemaGroup) (list : ListGroup) : Prop :=
  group.pathRev = list.pathRev ∧ group.remaining = list.remaining ∧
    ∀ name, group.names.contains name = list.names.contains name

private theorem dropWhile_agree {groups : List SchemaGroup} {lists : List ListGroup}
    (agree : List.Forall₂ Agree groups lists) :
    List.Forall₂ Agree (groups.dropWhile (·.remaining == 0)) (lists.dropWhile (·.remaining == 0)) := by
  induction agree with
  | nil => exact .nil
  | @cons group list _ _ head tail ih =>
    have remaining := head.2.1
    simp only [List.dropWhile_cons, remaining]
    split
    · exact ih
    · exact .cons head tail

private theorem go_eq {α : Type} (project : List (Nat × String) → PhysicalType → α) (maxDepth : Nat)
    (nodes : List SchemaElement) (ordinal : Nat) (groups : List SchemaGroup) (lists : List ListGroup)
    (leaves : List α) (agree : List.Forall₂ Agree groups lists) :
    schemaLeavesWith.go project maxDepth nodes ordinal groups leaves =
      listGo project maxDepth nodes ordinal lists leaves := by
  induction nodes generalizing ordinal groups lists leaves with
  | nil =>
    have dropped := dropWhile_agree agree
    unfold schemaLeavesWith.go listGo
    simp only
    generalize groups.dropWhile (·.remaining == 0) = groups at dropped ⊢
    generalize lists.dropWhile (·.remaining == 0) = lists at dropped ⊢
    cases dropped <;> rfl
  | cons node nodes ih =>
    have dropped := dropWhile_agree agree
    unfold schemaLeavesWith.go listGo
    simp only
    generalize groups.dropWhile (·.remaining == 0) = groups at dropped ⊢
    generalize lists.dropWhile (·.remaining == 0) = lists at dropped ⊢
    cases dropped with
    | nil => rfl
    | cons agreeHead agreeTail =>
      rename_i parent list ancestors ancestorLists
      obtain ⟨path, remaining, names⟩ := agreeHead
      simp only [names node.name, path, remaining, List.length_cons, agreeTail.length_eq]
      have inserted : Agree
          { pathRev := list.pathRev, remaining := list.remaining - 1,
            names := parent.names.insert node.name }
          { pathRev := list.pathRev, remaining := list.remaining - 1,
            names := node.name :: list.names } := by
        refine ⟨rfl, rfl, fun name => ?_⟩
        show (parent.names.insert node.name).contains name = (node.name :: list.names).contains name
        rw [Std.HashSet.contains_insert, List.contains_cons, names name, Bool.beq_comm]
      have fresh : ∀ path count, Agree { pathRev := path, remaining := count }
          { pathRev := path, remaining := count, names := [] } := fun _ _ =>
        ⟨rfl, rfl, fun name => by
          show ({} : Std.HashSet String).contains name = ([] : List String).contains name
          rw [Std.HashSet.contains_empty, List.contains_nil]⟩
      simp only [ih _ _ _ _ (.cons inserted agreeTail),
        ih _ _ _ _ (.cons (fresh _ _) (.cons inserted agreeTail))]
      rfl

private def listLeaves {α : Type} (project : List (Nat × String) → PhysicalType → α)
    (maxDepth : Nat) (schema : List SchemaElement) : Except ValidationError (List α) := do
  let root :: nodes := schema | throw .schema
  let some count := root.numChildren | throw .schema
  if root.physicalType.isSome || root.typeLength.isSome || count ≤ 0 ||
      (root.repetition.isSome && root.repetition != some .required) then throw .schema
  if maxDepth = 0 then throw .schemaDepth
  listGo project maxDepth nodes 1 [⟨[], count.toNat, []⟩] []

private theorem schemaLeavesWith_eq : @schemaLeavesWith = @listLeaves := by
  funext α project maxDepth schema
  have start : ∀ nodes count, schemaLeavesWith.go project maxDepth nodes 1 [⟨[], count, {}⟩] [] =
      listGo project maxDepth nodes 1 [⟨[], count, []⟩] [] := fun nodes count =>
    go_eq _ _ _ _ _ _ _ (.cons ⟨rfl, rfl, fun name => by
      show ({} : Std.HashSet String).contains name = ([] : List String).contains name
      rw [Std.HashSet.contains_empty, List.contains_nil]⟩ .nil)
  unfold schemaLeavesWith listLeaves
  simp only [start]
  rfl

open Silmaril.Formats.Parquet.Int32ByteArrayGroup
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.MixedV1

/-- The source opens under the ordered profile, all leaves are accounted for,
every footer group decodes, and the decoded groups are exactly `expected`. -/
private def readsExactly (source : Silmaril.Formats.Bytes) (expected : List (List Row)) : Bool :=
  match openFileOrdered {} source number text with
  | .ok checked =>
    decide (checked.snapshot.metadata.schema.length = 3) &&
      match (List.range checked.snapshot.groupCount).mapM (checked.readGroup {}) with
      | .ok groups => decide (groups = expected)
      | .error _ => false
  | .error _ => false

/-- Generic in the source, so no step here reduces concrete file bytes. -/
private theorem valid_of_readsExactly {source : Silmaril.Formats.Bytes} {expected : List (List Row)}
    (check : readsExactly source expected = true) :
    valid source (observation number text expected) := by
  unfold readsExactly at check
  split at check
  · rename_i checked opened
    simp only [Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨allLeaves, read⟩ := check
    split at read
    · rename_i groups decoded
      have groupsEq : groups = expected := of_decide_eq_true read
      subst groupsEq
      exact valid_of_complete_read (openFileOrdered_opened opened) opened allLeaves
        (openFileOrdered_bindings opened) decoded
    · exact absurd read Bool.false_ne_true
  · exact absurd check Bool.false_ne_true

/-- Kernel evaluation of the unmodified decoder on the fixture bytes. The
unfolding and the rewrite of the sibling-name `HashSet` to its proven-equal list
reference happen with the source abstracted; only `decide +kernel` sees the
concrete bytes. -/
private theorem readsExactly_of_eq : ∀ file, file = bytes → readsExactly file [rows] = true := by
  intro file same
  unfold readsExactly openFileOrdered openFile Snapshot.check Footer.validate Footer.schemaLeaves
  rw [schemaLeavesWith_eq]
  subst same
  decide +kernel

theorem valid_table : valid bytes table :=
  valid_of_readsExactly (readsExactly_of_eq bytes rfl)

end Silmaril.Proofs.Formats.Parquet.WholeFile.MixedV1
