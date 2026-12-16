module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Points
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Steps

/-! # Last jumps through padded and packed tables -/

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
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {env : Env α} {s t : σ} {x : Point α σ} {a : Value α}

private theorem exit_step (le : b ≤ B) (target : Fin (B + e)) (r : Flat p Φ (b + e) n) (i : Fin e) :
    LambdaSSA.Semantics.Region.Eval instr env (r.expandTo (relocate le) target).erase s (B + i.val) a t ↔
      Flat.Step instr env r s (i.natAdd b) a t := by
  rw [Flat.step_iff]
  constructor
  · rintro ⟨j, eq, run⟩
    have same : j = i.natAdd b := by
      apply Fin.ext
      unfold relocate at eq
      split at eq <;> simp only [Fin.val_natAdd] at * <;> omega
    exact same ▸ run
  · exact fun run => ⟨i.natAdd b, by rw [relocate_exit]; rfl, run⟩

theorem exit_point (d : Padding g h) (hx : x.inBounds b) (i : Fin e) :
    JumpAt instr env h.entry.erase (fun k => (h.block k).erase) s x (B + i.val) a t ↔
      ExitAt instr env g s i a t x := by
  cases x with
  | entry => simp only [JumpAt, At, ExitAt, d.entry, exit_step]
  | block j v m =>
    have hB : j < B := Nat.lt_of_lt_of_le hx d.le
    have eq := d.block ⟨j, hx⟩
    change h.block ⟨j, hB⟩ = _ at eq
    simp only [JumpAt, At, ExitAt, eq, exit_step]
    exact ⟨fun ⟨_, step⟩ => ⟨hx, step⟩, fun ⟨_, step⟩ => ⟨hB, step⟩⟩

theorem packed_exit_point (d : Padding g h) (typed : h.HasType β R D) (hx : x.inBounds b) (i : Fin e) :
    JumpAt instr env (entry h) (rows typed) s (encode x) 1 (packedExitValue i.val a) t ↔
      ExitAt instr env g s i a t x := by
  rw [jump_iff typed (bounds d hx), ← exit_point d hx]
  constructor
  · rintro ⟨j, v, run, tag⟩
    unfold Routed at tag
    split at tag
    · omega
    · have same := congrArg readTag tag.2
      simp only [readTag_pack, Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨hi, rfl⟩ := same
      have eq : B + i.val = j := by omega
      rw [eq]; exact run
  · exact fun run => ⟨_, _, run, by simp [Routed, Nat.not_lt_of_ge (Nat.le_add_right B i.val)]⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed
