module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured.Control
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured.Numeric

@[expose] public section

/-! # Structural induction over instructions and their bodies -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.Structured

variable {T : Typing} {Γ Δ Ξ : List String}

private theorem alloc (x : String) (ty : Target.TValType) :
    Runs T Γ Γ (allocLocal x ty) := fun _ hs => ⟨_, _, rfl, hs, rfl, rfl, trivial⟩

private theorem bindLocal (x w : String) :
    Runs T Γ (x :: Γ) (bindName x w) := by
  intro s hs
  subst Γ
  exact ⟨_, _, rfl, rfl, rfl, rfl, trivial⟩

private theorem cons {L : GC.LEnv} {i : TypedInstr} {is : List TypedInstr}
    (head : Runs T Γ Δ (lower L i)) (tail : Runs T Δ Ξ (is.mapM (lower L))) :
    Runs T Γ Ξ ((i :: is).mapM (lower L)) := by
  rw [List.mapM_cons]
  exact head.bind fun _ => tail.bind fun _ => Runs.pure trivial

theorem stepRuns (L : GC.LEnv) {i : TypedInstr} (ok : Step T Γ i Δ) :
    Runs T Γ Δ (lower L i) := by
  induction ok using Step.rec (motive_2 := fun Γ is Δ _ => Runs T Γ Δ (is.mapM (lower L))) with
  | nil => exact Runs.pure trivial
  | cons _ _ hd tl => exact cons hd tl
  | nop | char =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    exact Runs.read (Runs.pure (.inr (by simp)))
  | hole =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    exact Runs.read (Runs.pure (.inl rfl))
  | int num | float num =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    exact Runs.read (constRuns num)
  | get hx =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    apply Runs.read
    apply Runs.get
    intro s hs
    obtain ⟨w, hw⟩ := lookup hs hx
    rw [hw]
    exact Runs.pure (.inr (by simp))
  | set _ ih =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    apply Runs.read
    refine ih.bind fun _ => Runs.get fun _ _ => ?_
    split <;> exact Runs.pure (.inr (by simp))
  | update _ ok ih =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    apply Runs.read
    refine ih.bind fun _ => Runs.get fun _ _ => ?_
    split <;> exact Runs.binop ok fun _ => Runs.pure (.inr (by simp))
  | tee _ hx ih =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    apply Runs.read
    refine ih.bind fun _ => Runs.get fun s hs => ?_
    obtain ⟨w, hw⟩ := lookup hs hx
    rw [hw]
    exact Runs.pure (.inr (by simp))
  | declare =>
    apply finish
    simp only [lowerDescWith, Instr.desc, List.reverse_singleton, List.forIn_cons,
      bind_assoc, pure_bind, List.forIn_nil]
    apply Runs.read
    exact Runs.bind (alloc _ _) fun _ =>
      Runs.bind (bindLocal _ _) fun _ => Runs.pure (.inl rfl)
  | bind _ ih =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    apply Runs.read
    exact Runs.bind (alloc _ _) fun _ => ih.bind fun _ =>
      Runs.bind (bindLocal _ _) fun _ => Runs.pure (.inr (by simp))
  | drop _ ih =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    exact Runs.read (ih.bind fun _ => Runs.pure (.inr (by simp)))
  | seq _ ih =>
    apply finish
    simp only [lowerDescWith, Instr.desc]
    exact Runs.read (ih.bind fun _ => Runs.pure (.inl rfl))
  | bin _ _ ok left right => exact binRuns left right ok
  | unreachable =>
    apply control rfl
    simp only [Control.lowerOwned, Instr.desc]
    exact Runs.read (Runs.pure (.inr (by simp)))
  | ret _ ih =>
    apply control rfl
    simp only [Control.lowerOwned, Instr.desc]
    exact Runs.read (ih.bind fun _ => Runs.pure (.inr (by simp)))
  | br _ ih | brIf _ ih =>
    apply control rfl
    simp only [Control.lowerOwned, Instr.desc]
    exact Runs.read (ih.bind fun _ => Runs.bind (labelRuns _) fun _ => Runs.pure (.inr (by simp)))
  | @brTable _ _ _ _ ls _ ne _ index =>
    apply control rfl
    simp only [Control.lowerOwned, Instr.desc]
    apply Runs.read
    cases he : ls.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp he) ne
    | some =>
      exact Runs.bind (labelsRun _) fun _ => index.bind fun _ =>
        Runs.bind (labelRuns _) fun _ => Runs.pure (.inr (by simp))
  | select _ _ _ left right test =>
    apply control rfl
    simp only [Control.lowerOwned, Instr.desc]
    exact Runs.read (left.bind fun _ => right.bind fun _ => test.bind fun _ =>
      Runs.pure (.inr (by simp)))
  | block res _ ih | loop res _ ih =>
    apply control rfl
    simp only [Control.lowerOwned, Instr.desc]
    apply Runs.read
    exact Runs.bind (blockTypeRuns res) fun _ =>
      Runs.bind (Runs.inside ih.seq) fun _ => Runs.pure (.inr (by simp))
  | ite res _ _ _ test yes no => exact iteRuns res test yes no
  | while_ _ _ _ test body next => exact whileRuns test body next

theorem bodyRuns (L : GC.LEnv) {is : List TypedInstr} (ok : Body T Γ is Δ) :
    Runs T Γ Δ (is.mapM (lower L)) := by
  induction is generalizing Γ with
  | nil => cases ok; exact Runs.pure trivial
  | cons _ _ ih =>
    cases ok with
    | cons hd tl => exact cons (stepRuns L hd) (ih tl)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured
