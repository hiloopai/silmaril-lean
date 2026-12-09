module

public import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import Std.Data.HashSet.Lemmas
import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Formats.Parquet.Footer.ListNames

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Footer
open Silmaril.Formats.Parquet.Footer.ListNames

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

theorem schemaLeavesWith_eq : @schemaLeavesWith = @schemaLeavesWithList := by
  funext α project maxDepth schema
  have start : ∀ nodes count, schemaLeavesWith.go project maxDepth nodes 1 [⟨[], count, {}⟩] [] =
      listGo project maxDepth nodes 1 [⟨[], count, []⟩] [] := fun nodes count =>
    go_eq _ _ _ _ _ _ _ (.cons ⟨rfl, rfl, fun name => by
      show ({} : Std.HashSet String).contains name = ([] : List String).contains name
      rw [Std.HashSet.contains_empty, List.contains_nil]⟩ .nil)
  unfold schemaLeavesWith schemaLeavesWithList
  simp only [start]
  rfl

end Silmaril.Proofs.Formats.Parquet.Footer.ListNames
