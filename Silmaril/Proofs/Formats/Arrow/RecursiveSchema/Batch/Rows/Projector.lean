module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs
import Batteries.Data.List.Lemmas

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Rows

open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows

private theorem cells_wire {I L V : Type} {projector : Projector I L V}
    {positions : List (IndexedColumn I × Nat)} {values : List (Option V)}
    (aligned : List.Forall₂ (fun (column, slot) value => CellWireWith projector column slot value)
      positions values) : CellsWireWith projector positions values := by
  induction aligned with
  | nil => exact .nil
  | @cons position _ _ _ head _ ih =>
    cases position
    exact .cons head ih

private theorem bind_ok {α β E : Type} {input : Except E α} {next : α → Except E β}
    {out : β} (result : (input >>= next) = .ok out) :
    ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, result⟩

theorem readCellWith_wire {I L V : Type} {projector : Projector I L V}
    {depth slot : Nat} {column : IndexedColumn I} {cell : Option V}
    (read : readCellWith projector depth column slot = .ok cell) :
    CellWireWith projector column slot cell := by
  induction depth generalizing column slot cell with
  | zero => simp [readCellWith] at read
  | succ depth ih =>
    obtain ⟨presence, payload, children⟩ := column
    simp only [readCellWith] at read
    by_cases seen : presence.visible[slot]? = some true
    · cases valid : presence.valid[slot]? with
      | none => simp [seen, valid, throw] at read
      | some bit =>
        cases bit with
        | false =>
          simp [seen, valid, pure, Except.pure] at read
          subst cell
          exact .null seen valid
        | true =>
          have present : Present presence slot := ⟨seen, valid⟩
          simp only [seen, valid, bne_self_eq_false, Bool.false_eq_true, ite_false] at read
          cases shape : projector.branch payload with
          | leaf data =>
            cases found : projector.leaf data children.isEmpty slot <;>
              simp [shape, found, Except.map] at read
            subst cell
            exact .leaf present shape found
          | struct =>
            rw [shape] at read
            obtain ⟨fields, decoded, result⟩ := bind_ok read
            cases Except.ok.inj result
            apply CellWireWith.struct present shape
            apply cells_wire
            rw [List.forall₂_map_left_iff]
            exact (List.mapM_eq_ok_iff_forall₂.mp decoded).imp (fun _ _ item => ih item)
          | list offsets =>
            cases children with
            | nil => simp [shape, throw] at read
            | cons child rest =>
              cases rest with
              | cons _ _ => simp [shape, throw] at read
              | nil =>
                cases lo : offsets[slot]? with
                | none => simp [shape, lo, throw] at read
                | some start =>
                  cases hi : offsets[slot + 1]? with
                  | none => simp [shape, lo, hi, throw] at read
                  | some stop =>
                    simp only [shape, lo, hi] at read
                    split at read
                    · contradiction
                    · rename_i fit
                      obtain ⟨values, decoded, result⟩ := bind_ok read
                      cases Except.ok.inj result
                      have order : start ≤ stop := by
                        by_contra! h
                        exact fit (by simp [h])
                      apply CellWireWith.list present shape lo hi order
                      apply cells_wire
                      rw [List.forall₂_map_left_iff]
                      exact (List.mapM_eq_ok_iff_forall₂.mp decoded).imp (fun _ _ item => ih item)
    · have hidden : (presence.visible[slot]? != some true) = true := by simpa using seen
      simp [hidden, throw, bind, Except.bind] at read

theorem projectWith_wire {P I L V : Type} {index : P → I} {projector : Projector I L V} {depth : Nat}
    {physical : Formats.Arrow.RecursiveSchema.Batch.Semantics.Observation P} {logical : Observation V}
    (read : projectWith index projector depth physical = .ok logical) :
    ProjectionWireWith index projector physical logical := by
  unfold projectWith at read
  obtain ⟨rows, decoded, read⟩ := bind_ok read
  cases Except.ok.inj read
  refine ⟨rfl, (List.mapM_eq_ok_iff_forall₂.mp decoded).imp ?_⟩
  intro slot row checked
  apply cells_wire
  rw [List.forall₂_map_left_iff]
  have raw : ((List.map (IndexedColumn.ofColumnWith index) physical.columns).mapM
      (fun column => readCellWith projector depth column slot)) = .ok row := by
    cases raw : ((List.map (IndexedColumn.ofColumnWith index) physical.columns).mapM
        (fun column => readCellWith projector depth column slot)) with
    | error => simp [raw, Except.mapError] at checked
    | ok rawRows => simpa [raw, Except.mapError] using checked
  rw [List.mapM_map] at raw
  exact (List.mapM_eq_ok_iff_forall₂.mp raw).imp (fun _ _ cell => readCellWith_wire cell)

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Rows
