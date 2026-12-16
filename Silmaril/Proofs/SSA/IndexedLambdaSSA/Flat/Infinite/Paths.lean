module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Native
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding

/-! # The reachable transition systems agree point by point -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open LambdaSSA.Semantics (Env extend)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s : σ} {x y : Point α σ}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

private theorem arrives_iff (le : b ≤ B) (target : Fin (B + e)) (r : Flat p Φ (b + e) n) :
    NativeArrives instr env (r.expandTo (relocate le) target) s y ↔ Arrives instr env r s y := by
  cases y with
  | entry => rfl
  | block j a t =>
    constructor
    · rintro ⟨hj, jump⟩
      obtain ⟨i, rfl, step⟩ := (Flat.step_iff _ _ _).mp jump
      revert hj step
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [relocate_block]
        exact fun step _ => ⟨k.isLt, step⟩
      · rw [relocate_exit]
        exact fun _ hi => (Nat.not_lt_of_ge (Nat.le_add_right B k.val) hi).elim
    · rintro ⟨hj, step⟩
      refine ⟨Nat.lt_of_lt_of_le hj le, (Flat.step_iff _ _ _).mpr ⟨_, ?_, step⟩⟩
      rw [relocate_block]
      rfl

theorem transfer_iff (d : Padding g h) (hx : x.inBounds b) :
    NativeTransfer instr env h s x y ↔ Transfer instr env g s x y := by
  cases x with
  | entry =>
    simp only [NativeTransfer, Transfer, d.entry, arrives_iff]
  | block i a t =>
    have hB : i < B := Nat.lt_of_lt_of_le hx d.le
    have eq := d.block ⟨i, hx⟩
    change h.block ⟨i, hB⟩ = _ at eq
    simp only [NativeTransfer, Transfer, eq, arrives_iff]
    exact ⟨fun ⟨_, step⟩ => ⟨hx, step⟩, fun ⟨_, step⟩ => ⟨hB, step⟩⟩

theorem primitive_iff (d : Padding g h) (hx : x.inBounds b) :
    NativeLocal instr prim env h s x ↔ AtPrimitive instr prim env g s x := by
  cases x with
  | entry =>
    simp only [NativeLocal, AtPrimitive, d.entry, local_iff]
  | block i a t =>
    have hB : i < B := Nat.lt_of_lt_of_le hx d.le
    have eq := d.block ⟨i, hx⟩
    change h.block ⟨i, hB⟩ = _ at eq
    simp only [NativeLocal, AtPrimitive, eq, local_iff]
    exact ⟨fun ⟨_, div⟩ => ⟨hx, div⟩, fun ⟨_, div⟩ => ⟨hB, div⟩⟩

theorem transfer_block (step : Transfer instr env g s x y) :
    ∃ (i : Fin b) (a : Value α) (t : σ), y = .block i.val a t := by
  cases x with
  | entry =>
    cases y with
    | entry => exact step.elim
    | block j a t => obtain ⟨hj, _⟩ := step; exact ⟨⟨j, hj⟩, a, t, rfl⟩
  | block =>
    obtain ⟨_, step⟩ := step
    cases y with
    | entry => exact step.elim
    | block j a t => obtain ⟨hj, _⟩ := step; exact ⟨⟨j, hj⟩, a, t, rfl⟩

theorem reach_inBounds (reached : Reach (Transfer instr env g s) x) : x.inBounds b := by
  cases reached with
  | refl => trivial
  | tail _ step =>
    obtain ⟨i, _, _, rfl⟩ := transfer_block step
    exact i.isLt

theorem reach_iff (d : Padding g h) :
    Reach (NativeTransfer instr env h s) x ↔ Reach (Transfer instr env g s) x := by
  constructor
  · intro reached
    induction reached with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail ((transfer_iff d (reach_inBounds ih)).mp step)
  · intro reached
    induction reached with
    | refl => exact .refl
    | tail prev step ih => exact ih.tail ((transfer_iff d (reach_inBounds prev)).mpr step)

theorem path_iff (d : Padding g h) (path : Nat → Point α σ) :
    IsPath (NativeTransfer instr env h s) path ↔ IsPath (Transfer instr env g s) path := by
  constructor
  · intro hp
    exact ⟨hp.1, fun k => (transfer_iff d (reach_inBounds ((reach_iff d).mp (hp.reach k)))).mp
      (hp.2 k)⟩
  · intro hp
    exact ⟨hp.1, fun k => (transfer_iff d (reach_inBounds (hp.reach k))).mpr (hp.2 k)⟩

theorem reached_primitive_iff (d : Padding g h) :
    (Reach (NativeTransfer instr env h s) x ∧ NativeLocal instr prim env h s x) ↔
      Reach (Transfer instr env g s) x ∧ AtPrimitive instr prim env g s x := by
  rw [reach_iff d]
  exact and_congr_right (fun hr => primitive_iff d (reach_inBounds hr))

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite
