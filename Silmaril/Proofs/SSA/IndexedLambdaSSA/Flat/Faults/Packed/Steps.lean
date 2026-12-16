module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Points

/-! # Exact successor sets of the reachable dispatcher states -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed
open LambdaSSA.Semantics (Env)
open LambdaSSA.Region (packedExitValue)

universe u v w z
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {α : Type w} {σ : Type z}
  {p : Profile} {b B e n j : Nat} {R : Fin B → τ} {D : Fin e → τ} {β : BoundCtx τ n}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {faults : Φ → Value α → σ → σ → Prop}
  {env : Env α} {s t : σ} {x y : Point α σ} {a : Value α}

private theorem next_iff {r : LambdaSSA.Region Φ} {rs : Fin B → LambdaSSA.Region Φ} :
    Next instr env r rs s x y ↔
      ∃ i v t, y = .block i v t ∧ i < B ∧ JumpAt instr env r rs s x i v t := by
  cases x <;> cases y <;> simp [Next, JumpAt, At, and_left_comm]

theorem bounds {x : Point α σ} (d : Padding g h) (hx : x.inBounds b) : x.inBounds B := by
  cases x with
  | entry => trivial
  | block => exact Nat.lt_of_lt_of_le hx d.le

theorem jump_iff (typed : h.HasType β R D) (hx : x.inBounds B) :
    JumpAt instr env (entry h) (rows typed) s (encode x) j a t ↔
      ∃ i v, JumpAt instr env h.entry.erase (fun k => (h.block k).erase) s x i v t ∧
        Routed B i v j a := by
  cases x with
  | entry => exact entry_eval h
  | block i a m =>
    constructor
    · rintro ⟨_, step⟩
      obtain ⟨l, v, run, tag⟩ := (row_eval typed ⟨i, hx⟩).mp step
      exact ⟨l, v, ⟨hx, run⟩, tag⟩
    · rintro ⟨l, v, ⟨_, run⟩, tag⟩
      exact ⟨by decide, (row_eval typed ⟨i, hx⟩).mpr ⟨l, v, run, tag⟩⟩

theorem fault_at (typed : h.HasType β R D) (hx : x.inBounds B) :
    FaultAt instr faults env (entry h) (rows typed) s t (encode x) ↔
      FaultAt instr faults env h.entry.erase (fun k => (h.block k).erase) s t x := by
  cases x with
  | entry => exact entry_fault h
  | block i a m =>
    exact ⟨fun ⟨_, fail⟩ => ⟨hx, (row_fault typed ⟨i, hx⟩).mp fail⟩,
      fun ⟨_, fail⟩ => ⟨by decide, (row_fault typed ⟨i, hx⟩).mpr fail⟩⟩

theorem successors (d : Padding g h) (typed : h.HasType β R D) (hx : x.inBounds b) :
    transfer instr env typed s (encode x) y ↔ ∃ z, Transfer instr env g s x z ∧ encode z = y := by
  have hb := bounds d hx
  constructor
  · intro step
    obtain ⟨j, v, t, rfl, inside, run⟩ := next_iff.mp step
    obtain ⟨i, a, jump, tag⟩ := (jump_iff typed hb).mp run
    by_cases hi : i < B
    · rw [Routed, ite_eq_left hi] at tag
      obtain ⟨rfl, rfl⟩ := tag
      refine ⟨.block i a t, (d.transfer_iff hx).mp ?_, rfl⟩
      rw [← native_next]
      exact next_iff.mpr ⟨i, a, t, rfl, hi, jump⟩
    · rw [Routed, ite_eq_right hi] at tag
      omega
  · rintro ⟨z, step, rfl⟩
    have native := (d.transfer_iff hx).mpr step
    rw [← native_next] at native
    obtain ⟨i, a, t, rfl, hi, jump⟩ := next_iff.mp native
    refine next_iff.mpr ⟨0, packedExitValue i a, t, rfl, by decide, ?_⟩
    exact (jump_iff typed hb).mpr ⟨i, a, jump, by simp [Routed, hi]⟩

theorem primitive (d : Padding g h) (typed : h.HasType β R D) (hx : x.inBounds b) :
    FaultAt instr faults env (entry h) (rows typed) s t (encode x) ↔
      AtPrimitive instr (fun f a m => faults f a m t) env g s x :=
  (fault_at typed (bounds d hx)).trans ((native_faultAt h).trans (d.primitive_iff hx))

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed
