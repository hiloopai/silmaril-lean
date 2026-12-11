module

import Silmaril.Semantics.SQLite.Relational.Schema.Generated.Thms

/-! Logical observations for generated.sql and formal negative controls. -/

namespace Silmaril.SQLite.Relational.Resolved.Generated

open SelectWhere (Expr checkedReferenceProfile)

private abbrev lang := language (Query := Empty) Empty.elim (fun _ => Empty)
private abbrev saved : Expr (Fin 3) := .ifnull2 (.col 2) (.lit (.integer 7))
private abbrev live : Expr (Fin 3) := .ifnull2 (.col 0) (.col 0)

private abbrev demo : Table lang where
  name := "demo"
  mode := .strict
  width := 3
  column i := ⟨Vector.get #v["raw", "saved", "live"] i, .strict .any, none, false⟩
  source := Vector.get #v[.supplied none, .generated .stored saved, .generated .virtual live]
  layout := .rowid none

private theorem wf : demo.WF where
  names := by unfold Function.Injective; decide +kernel
  types := fun _ => trivial
  supplied := ⟨0, rfl⟩
  ranked := by
    refine ⟨Vector.get #v[0, 2, 1], ?_⟩
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨.supplied _, .generated _ _ (by decide +kernel), .generated _ _ (by decide +kernel)⟩
  layout := .hidden

example : (demo.source 2).dependencies = [0, 0] := rfl
example : demo.depends 2 1 := (depends_iff (t := demo) (i := 1) rfl 2).2 (by decide)
example : WellFounded demo.depends := wf.wellFounded

private abbrev nullInput : Fin 3 → SqlValue := Vector.get #v[.null, .integer 7, .null]
private abbrev padded : Fin 3 → SqlValue := fun _ => .text (.utf8 "00042")

private theorem equations (r : Fin 3 → SqlValue)
    (hs : cell? demo checkedReferenceProfile 1 saved r = some (r 1))
    (hl : cell? demo checkedReferenceProfile 2 live r = some (r 2)) :
    Satisfies demo checkedReferenceProfile r := by
  unfold Satisfies
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ impossible; cases impossible
  · intro _ _ generated; cases generated; exact hs
  · intro _ _ generated; cases generated; exact hl

example : Satisfies demo checkedReferenceProfile nullInput := equations _ rfl rfl
example : Satisfies demo checkedReferenceProfile padded := equations _ rfl rfl

-- These equations fix both generated cells even though the stored
-- column precedes its virtual input in the declaration.
example (r : Fin 3 → SqlValue) (h : Satisfies demo checkedReferenceProfile r)
    (input : r 0 = .null) : r = nullInput := by
  refine unique wf h (equations nullInput rfl rfl) ?_
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  refine ⟨fun _ => input, ?_, ?_⟩ <;> intro impossible <;> cases impossible

-- Incorrect STORED readback for the NULL input.
private abbrev stale : Fin 3 → SqlValue := Vector.get #v[.null, .integer 8, .null]

example : ¬Satisfies demo checkedReferenceProfile stale := by
  intro h
  have wrong := h 1 .stored saved rfl
  exact (by decide : some (SqlValue.integer 7) ≠ some (.integer 8)) wrong

-- A syntactic self-read counts even if this evaluator would skip the branch.
private abbrev skipped : Expr (Fin 3) := .ifnull2 (.lit (.integer 7)) (.col 1)
private abbrev recursive : Table lang :=
  { demo with source := Vector.get #v[.supplied none, .generated .stored skipped, .generated .virtual live] }

example (r : Fin 3 → SqlValue) : skipped.eval checkedReferenceProfile r = .ok (.integer 7) := rfl
example : ¬recursive.WF := by
  intro h
  exact no_self_read h (i := 1) (e := skipped) rfl (by decide)

-- The cycle runs through IFNULL's second operand.
private abbrev cycle : Table lang :=
  { demo with
    source := Vector.get #v[.supplied none, .generated .stored (.ifnull2 (.col 0) (.col 2)),
      .generated .virtual (.col 1)] }

example : ¬cycle.WF := by
  intro h
  obtain ⟨rank, ranked⟩ := h.ranked
  exact Nat.lt_asymm ((ranked 1).decreases 2 (by decide)) ((ranked 2).decreases 1 (by decide))

end Silmaril.SQLite.Relational.Resolved.Generated
