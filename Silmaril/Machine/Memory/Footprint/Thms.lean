module

public import Silmaril.Machine.Memory.Footprint.Defs
public import Silmaril.Machine.Memory.Uninit.Thms
public import Silmaril.Prelude.Cellwise.Footprint.Point.Thms
import Silmaril.Proofs.Machine.Memory.Footprint

/-!
# Executable scope operations on memories: theorems

The actual support of `m.point` is the canonical `Memory.footprint`
(`cells_ofSupport_point`), and `point` sends `restrictScope`, `eraseScope`,
`overwriteScope` and `patchDefined` to the canonical `restrict` and to `Footprint.erase`,
`Footprint.overwrite` and `Footprint.patch`. Determinism of `point` is the canonical
`Memory.deterministic_point`.
-/

public section

namespace Silmaril.Machine.Memory

open Silmaril.Cellwise Silmaril.Cellwise.Footprint Silmaril.Footprint
open Silmaril.Proofs.Machine.Memory.Footprint

variable {s : Footprint} {m : Memory} {i : Nat}

/-- The actual support of a memory's point is the canonical `Memory.footprint`. -/
theorem cells_ofSupport_point (m : Memory) : (ofSupport m.point).cells = m.footprint := rfl

@[simp high] theorem mem_ofSupport_point : i ∈ ofSupport m.point ↔ (m.readByte? i).isSome :=
  Memory.mem_footprint m i

theorem Nondet.cells_ofSupport_point (n : Nondet) :
    (ofSupport n.point).cells = n.footprint := rfl

theorem Uninit.cells_ofSupport_point (u : Uninit) :
    (ofSupport u.point).cells = u.footprint := rfl

@[simp] theorem Nondet.mem_footprint (n : Nondet) (i : Nat) :
    i ∈ n.footprint ↔ (n.point i).Nonempty := Iff.rfl

@[simp] theorem Uninit.mem_footprint (u : Uninit) (i : Nat) :
    i ∈ u.footprint ↔ (u.point i).Nonempty := Iff.rfl

@[simp] theorem footprint_toNondet (m : Memory) : m.toNondet.footprint = m.footprint := rfl

@[simp] theorem Uninit.footprint_freeze (u : Uninit) : u.freeze.footprint = u.footprint := rfl

@[simp] theorem Nondet.footprint_toUninit (n : Nondet) :
    n.toUninit.footprint = n.footprint := n.toUninit_support

/-- Rewrite the actual footprint in any comparison, even when byte choices widen. -/
@[simp] theorem Nondet.ofSupport_toUninit (n : Nondet) :
    ofSupport n.toUninit.point = ofSupport n.point := cells_injective n.toUninit_support

theorem minSupport_iff_exactSupportOn (F : Footprint) (p : BytePoint) :
    MinSupport F p ↔ ExactSupportOn F.cells p := Set.inter_eq_left.symm

theorem exactSupport_iff_min_max (F : Footprint) (p : BytePoint) :
    ExactSupport F p ↔ MinSupport F p ∧ MaxSupport F p :=
  ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

theorem MaxSupport.finiteSupport {F : Footprint} {p : BytePoint}
    (h : MaxSupport F p) (hF : F.Finite) : FiniteSupport p :=
  finite_ofSupport_iff.mp (hF.anti h)

theorem point_restrictScope [DecidablePred (· ∈ s)] (m : Memory) :
    (restrictScope s m).point = restrict s.cells m.point :=
  point_restrictScope' m

theorem point_eraseScope [DecidablePred (· ∈ s)] (m : Memory) :
    (eraseScope s m).point = Silmaril.Cellwise.Footprint.erase s m.point :=
  point_eraseScope' m

theorem point_overwriteScope [DecidablePred (· ∈ s)] (q p : Memory) :
    (overwriteScope s q p).point = Silmaril.Cellwise.Footprint.overwrite s q.point p.point :=
  point_overwriteScope' q p

theorem point_patchDefined (q p : Memory) :
    (patchDefined q p).point = Silmaril.Cellwise.Footprint.patch q.point p.point :=
  point_patchDefined' q p

end Silmaril.Machine.Memory
