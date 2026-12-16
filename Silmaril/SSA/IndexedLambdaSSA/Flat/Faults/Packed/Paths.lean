module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Points
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Steps
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Paths

/-! # Pointwise correspondence after packing, with arbitrary captures -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding

open Silmaril.Isotope Flat.Faults Flat.Faults.Packed
open LambdaSSA.Semantics (Env)
open LambdaSSA.FiniteCFG (packedExecutionRegion)

universe u v w z
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {α : Type w} {σ : Type z}
  {p : Profile} {b B e n : Nat} {R : Fin B → τ} {D : Fin e → τ} {β : BoundCtx τ n}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {faults : Φ → Value α → σ → σ → Prop}
  {env : Env α} {s t : σ} {x y : Point α σ} {f : Φ} {a : Value α}
  (d : Padding g h) (typed : h.HasType β R D)

include d

/-- There is no condition on the proposed native destination. -/
theorem packed_successors (hx : x.inBounds b) :
    Packed.transfer instr env typed s (encode x) y ↔ ∃ z, Transfer instr env g s x z ∧ encode z = y :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.successors d typed hx

theorem packed_reach_iff :
    Reach (Packed.transfer instr env typed s) y ↔ ∃ x, Reach (Transfer instr env g s) x ∧ encode x = y :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.reach_iff d typed

/-- Neither an ill-shaped tag nor one referring to an added or
out-of-range block can occur in a reachable dispatcher state. -/
theorem packed_decode (hr : Reach (Packed.transfer instr env typed s) y) :
    ∃ x, decode y = some x ∧ x.inBounds b ∧ encode x = y := by
  obtain ⟨x, hx, rfl⟩ := (d.packed_reach_iff typed).mp hr
  exact ⟨x, decode_encode x, reach_inBounds hx, rfl⟩

theorem packed_prefix_iff (path : Nat → Point α σ) (k : Nat) :
    Prefix (Packed.transfer instr env typed s) (encode ∘ path) k ↔ Prefix (Transfer instr env g s) path k :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.prefix_iff d typed path k

theorem packed_prefix_reflect {trace : Nat → Point α σ} {k : Nat}
    (hp : Prefix (Packed.transfer instr env typed s) trace k) :
    ∃ path, Prefix (Transfer instr env g s) path k ∧ ∀ i ≤ k, encode (path i) = trace i :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.prefix_reflect d typed hp

/-- Exactly one dispatcher transfer per original transfer. -/
theorem packed_path_iff (path : Nat → Point α σ) :
    IsPath (Packed.transfer instr env typed s) (encode ∘ path) ↔ IsPath (Transfer instr env g s) path :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.path_iff d typed path

/-- Every actual infinite dispatcher path comes from a unique source
stream, including all payloads and states. -/
theorem packed_path_unique (trace : Nat → Point α σ) :
    IsPath (Packed.transfer instr env typed s) trace ↔
      ∃! path, IsPath (Transfer instr env g s) path ∧ encode ∘ path = trace :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.path_unique d typed trace

theorem packed_fault_at (hx : x.inBounds b) :
    FaultAt instr faults env (Packed.entry h) (rows typed) s t (encode x) ↔
      AtPrimitive instr (fun f a m => faults f a m t) env g s x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.primitive d typed hx

theorem packed_fault_iff :
    LambdaSSA.Semantics.Region.Fault instr faults env (packedExecutionRegion typed) s t ↔
      Fails instr faults env g s t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.fault_iff d typed

theorem packed_requests_iff :
    Requests instr env (packedExecutionRegion typed) s f a t ↔ Invokes instr env g s f a t :=
  requests_iff_probe.trans (d.packed_fault_iff typed)

theorem packed_blocked_iff {prim : Φ → Value α → σ → Prop} :
    (Requests instr env (packedExecutionRegion typed) s f a t ∧ Blocked instr faults prim f a t) ↔
      Invokes instr env g s f a t ∧ Blocked instr faults prim f a t :=
  and_congr (d.packed_requests_iff typed) Iff.rfl

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding
