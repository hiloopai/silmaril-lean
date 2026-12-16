module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Native
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.Paths

/-! # Exact paths, primitive prefixes and divergence under padding -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s : σ} {x y : Point α σ}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

/-- Each transition consumes a jump. There is no stuttering rule at the entry or an exit. -/
theorem transfer_block (step : Transfer instr env g s x y) :
    ∃ (i : Fin b) (a : Value α) (t : σ), y = .block i.val a t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.transfer_block step

theorem reach_inBounds (reached : Reach (Transfer instr env g s) x) : x.inBounds b :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.reach_inBounds reached

/-- With no internal blocks there cannot be an infinite path of transfers. -/
theorem no_blocks (g : FiniteCFG p Φ 0 e n) : ¬ RunsForever instr env g s := by
  rintro ⟨path, hp⟩
  obtain ⟨i, _⟩ := transfer_block (hp.2 0)
  exact i.elim0

namespace Padding

/-- From an original source, *all* native internal successors are precisely
the indexed ones. There is no restriction on the proposed destination. -/
theorem transfer_iff (d : Padding g h) (hx : x.inBounds b) :
    NativeTransfer instr env h s x y ↔ Transfer instr env g s x y :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.transfer_iff d hx

theorem primitive_iff (d : Padding g h) (hx : x.inBounds b) :
    NativeLocal instr prim env h s x ↔ AtPrimitive instr prim env g s x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.primitive_iff d hx

theorem reach_iff (d : Padding g h) :
    Reach (NativeTransfer instr env h s) x ↔ Reach (Transfer instr env g s) x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.reach_iff d

/-- No execution from the native entry can reach any inserted block. -/
theorem inBounds (d : Padding g h) (hx : Reach (NativeTransfer instr env h s) x) :
    x.inBounds b :=
  reach_inBounds (d.reach_iff.mp hx)

/-- A finite path to a divergent primitive can be reflected at its exact endpoint. -/
theorem reached_primitive_iff (d : Padding g h) :
    (Reach (NativeTransfer instr env h s) x ∧ NativeLocal instr prim env h s x) ↔
      Reach (Transfer instr env g s) x ∧ AtPrimitive instr prim env g s x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.reached_primitive_iff d

/-- The very same stream witnesses both paths, including every silent jump,
block number, payload and state. -/
theorem path_iff (d : Padding g h) (path : Nat → Point α σ) :
    IsPath (NativeTransfer instr env h s) path ↔ IsPath (Transfer instr env g s) path :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.path_iff d path

/-- Arbitrary predicates on the stream may be imposed without changing the comparison. -/
theorem observed_path_iff (d : Padding g h) (observe : (Nat → Point α σ) → Prop) :
    (∃ path, IsPath (NativeTransfer instr env h s) path ∧ observe path) ↔
      ∃ path, IsPath (Transfer instr env g s) path ∧ observe path := by
  simp only [d.path_iff]

theorem internal_iff (d : Padding g h) :
    LambdaSSA.Semantics.Diverges instr (.region env h.erase s) ↔ RunsForever instr env g s := by
  simp only [native_internal_iff, d.path_iff, RunsForever]

theorem external_iff (d : Padding g h) :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env h.erase s) ↔
      RunsForever instr env g s ∨ ReachesPrimitive instr prim env g s := by
  simp only [native_external_iff, d.path_iff, d.reached_primitive_iff, RunsForever, ReachesPrimitive]

end Padding
end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
