module

public import Silmaril.Prelude.PossibleString.Footprint.Exec.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Point.Thms
import Silmaril.Proofs.Prelude.PossibleString.FootprintExec

/-!
# Executable views of footprint operations: theorems

The set-valued view `ofReader` is injective and deterministic, its support is where
the reader returns a value, and it commutes with restrict, erase, overwrite and
patch.
-/

public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Proofs.Prelude.PossibleString.FootprintExec

universe u

variable {α : Type u} {m q p : Nat → Option α} {s : Footprint} {i : Nat} {x : α}

@[simp] theorem mem_ofReader : x ∈ ofReader m i ↔ m i = some x := Iff.rfl

theorem ofReader_apply_none (h : m i = none) : ofReader m i = ∅ := by
  ext x; simp [h]

theorem ofReader_apply_some (h : m i = some x) : ofReader m i = {x} := by
  ext y; simp [h, eq_comm]

theorem ofReader_deterministic (m : Nat → Option α) : Deterministic (ofReader m) :=
  fun _ _ hx _ hy => Option.some_injective _ (hx.symm.trans hy)

@[simp high] theorem mem_ofSupport_ofReader : i ∈ ofSupport (ofReader m) ↔ (m i).isSome :=
  mem_ofSupport_ofReader'

theorem ofReader_injective : Function.Injective (ofReader (α := α)) := by
  intro m n h
  funext i
  exact Option.ext fun x => Set.ext_iff.1 (congrFun h i) x

theorem ofReader_restrictReader [DecidablePred (· ∈ s)] (m : Nat → Option α) :
    ofReader (restrictReader s m) = restrict s.cells (ofReader m) := funext fun i => by
  by_cases h : i ∈ s
  · rw [restrict_apply_of_mem h]; ext x; simp [restrictReader, h]
  · rw [restrict_apply_of_not_mem h]; ext x; simp [restrictReader, h]

theorem ofReader_eraseReader [DecidablePred (· ∈ s)] (m : Nat → Option α) :
    ofReader (eraseReader s m) = s.erase (ofReader m) := funext fun i => by
  by_cases h : i ∈ s
  · rw [erase_apply_of_mem h]; ext x; simp [eraseReader, h]
  · rw [erase_apply_of_not_mem h]; ext x; simp [eraseReader, h]

theorem ofReader_overwriteReader [DecidablePred (· ∈ s)] (q p : Nat → Option α) :
    ofReader (overwriteReader s q p) = s.overwrite (ofReader q) (ofReader p) := funext fun i => by
  by_cases h : i ∈ s
  · rw [overwrite_apply_of_mem h]; ext x; simp [overwriteReader, h]
  · rw [overwrite_apply_of_not_mem h]; ext x; simp [overwriteReader, h]

theorem ofReader_patchReader (q p : Nat → Option α) :
    ofReader (patchReader q p) = patch (ofReader q) (ofReader p) :=
  ofReader_patchReader' q p

end Silmaril.PossibleString.Footprint
