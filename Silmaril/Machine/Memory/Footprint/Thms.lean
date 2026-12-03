module

public import Silmaril.Machine.Memory.Footprint.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Point.Thms
import Silmaril.Proofs.Machine.Memory.Footprint

/-!
# Executable scope operations on memories: theorems

`Memory.point` is deterministic, its actual support is where the memory returns a
byte, and it sends `restrictScope`, `eraseScope`, `overwriteScope` and `patch` to the
canonical `restrict` and to `Footprint.erase`, `Footprint.overwrite` and
`Footprint.patch`.
-/

public section

namespace Silmaril.Machine.Memory

open Silmaril.PossibleString Silmaril.PossibleString.Footprint
open Silmaril.Proofs.Machine.Memory.Footprint

variable {s : Footprint} {m : Memory} {i : Nat}

theorem point_deterministic (m : Memory) : Deterministic m.point :=
  point_deterministic' m

@[simp high] theorem mem_ofSupport_point : i ∈ ofSupport m.point ↔ (m i).isSome :=
  mem_ofSupport_point'

theorem point_restrictScope [DecidablePred (· ∈ s)] (m : Memory) :
    (restrictScope s m).point = restrict s.cells m.point :=
  point_restrictScope' m

theorem point_eraseScope [DecidablePred (· ∈ s)] (m : Memory) :
    (eraseScope s m).point = s.erase m.point :=
  point_eraseScope' m

theorem point_overwriteScope [DecidablePred (· ∈ s)] (q p : Memory) :
    (overwriteScope s q p).point = s.overwrite q.point p.point :=
  point_overwriteScope' q p

theorem point_patch (q p : Memory) : (patch q p).point = Footprint.patch q.point p.point :=
  point_patch' q p

end Silmaril.Machine.Memory
