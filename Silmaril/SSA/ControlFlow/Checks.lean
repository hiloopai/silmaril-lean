module

import Silmaril.SSA.ControlFlow.Examples.Thms
import Silmaril.SSA.ControlFlow.Regions.Thms

/-! Kernel checks for ambiguous labels, dynamic transfers, open exits,
loops, stuck execution, and an escape which bypasses a trap. -/

namespace Silmaril.SSA.ControlFlow.Checks
open Silmaril.Semantics.Region
open Silmaril.Logic.Hoare.Fragment
open Examples

private def Args : Bool → Type
  | true => Word
  | false => Bool

private def read : (l : Bool) → Word → Option (Args l)
  | true, x => some x
  | false, x => if x = 1 then some true else none

private def table : List (Nat × Bool) := [(16, true), (20, false)]

example : dispatch? table read (some 16) 7 = some ⟨true, 7#32⟩ := rfl
example : dispatch? table read (some 20) 1 = some ⟨false, true⟩ := rfl
example : (dispatch? table read (some 20) 2).isNone := by decide +kernel
example : (dispatch? table read none 7).isNone := rfl
example : (dispatch? table read (some 22) 7).isNone := rfl
example : (dispatch? ((16, false) :: table) read (some 16) 7).isNone := by decide +kernel

example : (Native.rtl? selectRTL model).isSome := by decide +kernel
example : (Native.rtl? { selectRTL with blocks := selectRTL.blocks ++ selectRTL.blocks } model).isNone :=
  by decide +kernel
example (σ : Store) (v : Word) : (Native.rtl selectRTL model).run 1 (2, v, σ) = some (2, v, σ) := rfl

-- Even an extensional match cannot justify two sources for the same label.
private def ambiguous : Tree.SegCFG Bool Unit Nat where
  region := ⟨0, ∅, ⟨⟨false, fun b => if b then some false else none⟩, fun _ => .segment () (some 0)⟩⟩
  successors _ := ∅

example : ¬ RegionParser.Parses ambiguous.flatten ambiguous := by
  intro parsed
  have collision := parsed.2.1.1 false true 0 rfl rfl
  cases collision

-- A semantic step can loop or leave on the same input.
private def choice : Blocks (fun _ : Bool => Unit) Empty Empty :=
  ⟨fun l => if l then some ⟨fun _ es _ => es = [], fun _ _ => False⟩ else none⟩

private def active := BlockSemantics.system choice
private def inside (l : Bool) : Prop := l = true

example : FirstExit active inside ⟨true, ()⟩ [] ⟨false, ()⟩ :=
  .leave rfl ⟨_, rfl, rfl⟩ (by change false ≠ true; decide)

private theorem forever : Diverges active inside ⟨true, ()⟩ :=
  ⟨fun _ => ⟨true, ()⟩, fun _ => [], rfl, fun _ => ⟨rfl, _, rfl, rfl⟩⟩

example : ¬ Finishes active inside ⟨true, ()⟩ := fun h => finishes_not_diverges h forever

-- An undeclared PC has no progress and cannot witness an infinite run.
example (σ : Store) : Stuck selectPC.system (.inl (99, σ)) :=
  ⟨(fun _ _ h => by cases h.2), fun _ h => h⟩

example (σ : Store) : ¬ Diverges selectPC.system Driver.internal (.inl (99, σ)) := by
  rintro ⟨s, es, start, h⟩
  have step := (h 0).2
  rw [start] at step; cases step.2

private def bad : (Program Word).Code Word Word := ⟨fun _ => .trap⟩

-- The same sequel is harmless for an escape, unsafe for fallthrough.
example : Silmaril.Logic.Hoare.Typed.TotalCorrectness (Kernel.semantics (fun A : Type => A) Word).logic
    Set.univ (Algebra.seq (fromSSA Sum.inr) bad) (fun a => {Sum.inr (selected a)}) := by
  rw [total_select]
  exact fun _ _ => rfl

example : ¬ Silmaril.Logic.Hoare.Typed.TotalCorrectness (Kernel.semantics (fun A : Type => A) Word).logic
    Set.univ (Algebra.seq (fromSSA Sum.inl) bad) (fun _ => Set.univ) := by
  rw [total_select]
  exact fun h => (Behavior.all_trap ..).mp (h (true, 1, 2) trivial)

end Silmaril.SSA.ControlFlow.Checks
