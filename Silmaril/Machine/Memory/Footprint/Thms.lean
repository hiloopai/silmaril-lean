module

public import Silmaril.Machine.Memory.Footprint.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Point.Thms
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

open Silmaril.PossibleString Silmaril.PossibleString.Footprint Silmaril.Footprint
open Silmaril.Proofs.Machine.Memory.Footprint

variable {s : Footprint} {m : Memory} {i : Nat}

/-- The actual support of a memory's point is the canonical `Memory.footprint`. -/
theorem cells_ofSupport_point (m : Memory) : (ofSupport m.point).cells = m.footprint := rfl

@[simp high] theorem mem_ofSupport_point : i ∈ ofSupport m.point ↔ (m.readByte? i).isSome :=
  Memory.mem_footprint m i

theorem point_restrictScope [DecidablePred (· ∈ s)] (m : Memory) :
    (restrictScope s m).point = restrict s.cells m.point :=
  point_restrictScope' m

theorem point_eraseScope [DecidablePred (· ∈ s)] (m : Memory) :
    (eraseScope s m).point = Silmaril.PossibleString.Footprint.erase s m.point :=
  point_eraseScope' m

theorem point_overwriteScope [DecidablePred (· ∈ s)] (q p : Memory) :
    (overwriteScope s q p).point = Silmaril.PossibleString.Footprint.overwrite s q.point p.point :=
  point_overwriteScope' q p

theorem point_patchDefined (q p : Memory) :
    (patchDefined q p).point = Silmaril.PossibleString.Footprint.patch q.point p.point :=
  point_patchDefined' q p

end Silmaril.Machine.Memory
