module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Local
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.Native

/-! # Infinite paths characterize native flat λSSA divergence -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {b e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s : σ}

theorem IsPath.reach {R : Point α σ → Point α σ → Prop} {path : Nat → Point α σ}
    (h : IsPath R path) (k : Nat) : Reach R (path k) := by
  induction k with
  | zero => rw [h.1]
  | succ k ih => exact ih.tail (h.2 k)

/-- The native greatest fixed point witnesses a single infinite path of
successful jumps, even for infinitely branching instruction relations. -/
theorem native_internal_iff (g : LambdaSSA.FiniteCFG Φ b e n) :
    LambdaSSA.Semantics.Diverges instr (.region env g.erase s) ↔
      ∃ path, IsPath (NativeTransfer instr env g s) path :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.native_internal_iff g

/-- External may-divergence also admits a finite path to a divergent primitive.
The alternatives need not be disjoint. -/
theorem native_external_iff (g : LambdaSSA.FiniteCFG Φ b e n) :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env g.erase s) ↔
      (∃ path, IsPath (NativeTransfer instr env g s) path) ∨
      (∃ x, Reach (NativeTransfer instr env g s) x ∧ NativeLocal instr prim env g s x) :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.native_external_iff g

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
