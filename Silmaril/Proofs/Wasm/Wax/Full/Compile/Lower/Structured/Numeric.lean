module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured.Basic

@[expose] public section

/-! # Numeric instructions selected by the operand type -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.Structured

variable {T : Typing} {Γ Δ Ξ : List String} {L : GC.LEnv}

private theorem binop_ok {op : BinOp} {ty : ValType} (ok : supports op ty) :
    ∃ x, binop op ty = .ok x := by
  cases op <;> (try cases ‹Option Signage›) <;> cases ty <;>
    first | exact ⟨_, rfl⟩ | contradiction

private theorem not_ref {op : BinOp} {ty : ValType} (ok : supports op ty) (r : RefType) :
    ty ≠ .ref r := by
  rintro rfl
  cases op <;> (try cases ‹Option Signage›) <;> contradiction

theorem Runs.operand {α : Type} {i : TypedInstr} {f : ValType → LowerM α} {P : α → Prop}
    (h : Runs T Γ Δ (f ((T.valType? i).getD .i32)) P) :
    Runs T Γ Δ (operandType i >>= f) P := by
  unfold operandType
  rw [bind_assoc]
  apply Runs.read
  cases ht : T.valType? i <;> rw [ht] at h <;> exact h

theorem constRuns {i : TypedInstr} {s : String} (ok : numeric ((T.valType? i).getD .i32)) :
    Runs T Γ Γ (do
      let x ← liftE (const (← operandType i) s)
      pure [x]) (fun code => Hints.isEmpty i.hints ∨ code ≠ []) := by
  apply Runs.operand
  have he : ∃ x, const ((T.valType? i).getD .i32) s = .ok x := by
    generalize (T.valType? i).getD .i32 = ty at *
    cases ty <;> first | exact ⟨_, rfl⟩ | contradiction
  obtain ⟨x, hx⟩ := he
  rw [hx]
  exact Runs.pure (.inr (by simp))

theorem Runs.binop {α : Type} {v : TypedInstr} {op : BinOp} {f : Target.TInstr → LowerM α}
    {P : α → Prop} (ok : supports op ((T.valType? v).getD .i32))
    (h : ∀ x, Runs T Γ Δ (f x) P) :
    Runs T Γ Δ (do
      let ty ← operandType v
      let x ← liftE (binop op ty)
      f x) P := by
  apply Runs.operand
  obtain ⟨x, hx⟩ := binop_ok ok
  rw [hx]
  exact h x

theorem binRuns {a h l r} {op : Located BinOp} (left : Runs T Γ Δ (lower L l))
    (right : Runs T Δ Ξ (lower L r)) (ok : supports op.desc ((T.valType? l).getD .i32)) :
    Runs T Γ Ξ (lower L (.mk (.binOp op l r) a h)) := by
  apply finish
  simp only [lowerDescWith, Instr.desc]
  apply Runs.read
  split
  next ref he => exact absurd (by rw [he]; rfl) (not_ref ok ref)
  next =>
    exact left.bind fun _ => right.bind fun _ =>
      Runs.binop ok fun _ => Runs.pure (.inr (by simp))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured
