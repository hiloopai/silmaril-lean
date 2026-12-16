module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Returns
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Terminal

/-! # Last actions after a specified finite sequence of internal transfers -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding

open Silmaril.Isotope Flat.Faults Flat.Faults.Packed
open LambdaSSA.Semantics (Env)
open LambdaSSA.Region (packedExitValue)

universe u v w z
variable {Φ : Type v} {α : Type w} {σ : Type z} {p : Profile} {b B e n k : Nat}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {faults : Φ → Value α → σ → σ → Prop}
  {env : Env α} {s t : σ} {x : Point α σ} {a : Value α} (d : Padding g h)

include d

theorem exit_point_iff (hx : x.inBounds b) (i : Fin e) :
    JumpAt instr env h.entry.erase (fun k => (h.block k).erase) s x (B + i.val) a t ↔
      ExitAt instr env g s i a t x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.exit_point d hx i

theorem exit_prefix_iff (path : Nat → Point α σ) (i : Fin e) :
    (Prefix (NativeTransfer instr env h s) path k ∧
      JumpAt instr env h.entry.erase (fun j => (h.block j).erase) s (path k) (B + i.val) a t) ↔
    (Prefix (Transfer instr env g s) path k ∧ ExitAt instr env g s i a t (path k)) := by
  rw [d.prefix_iff]
  exact and_congr_right (fun hp => d.exit_point_iff (reach_inBounds (hp.reach le_rfl)) i)

variable {τ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {R : Fin B → τ} {D : Fin e → τ} {β : BoundCtx τ n} (typed : h.HasType β R D)

theorem packed_exit_point_iff (hx : x.inBounds b) (i : Fin e) :
    JumpAt instr env (Packed.entry h) (rows typed) s (encode x) 1 (packedExitValue i.val a) t ↔
      ExitAt instr env g s i a t x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.packed_exit_point d typed hx i

theorem packed_exit_prefix_iff (path : Nat → Point α σ) (i : Fin e) :
    (Prefix (Packed.transfer instr env typed s) (encode ∘ path) k ∧
      JumpAt instr env (Packed.entry h) (rows typed) s (encode (path k)) 1 (packedExitValue i.val a) t) ↔
    (Prefix (Transfer instr env g s) path k ∧ ExitAt instr env g s i a t (path k)) := by
  rw [d.packed_prefix_iff typed]
  exact and_congr_right (fun hp => d.packed_exit_point_iff typed (reach_inBounds (hp.reach le_rfl)) i)

/-- Instantiating the fault relation with a singleton call test observes
a request at the end of this exact prefix, even in a nonreturning body. -/
theorem packed_fault_prefix_iff (path : Nat → Point α σ) :
    (Prefix (Packed.transfer instr env typed s) (encode ∘ path) k ∧
      FaultAt instr faults env (Packed.entry h) (rows typed) s t (encode (path k))) ↔
    (Prefix (Transfer instr env g s) path k ∧
      AtPrimitive instr (fun f a m => faults f a m t) env g s (path k)) := by
  rw [d.packed_prefix_iff typed]
  exact and_congr_right (fun hp => d.packed_fault_at typed (reach_inBounds (hp.reach le_rfl)))

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding
