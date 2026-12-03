module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Point.Defs

/-!
# Executable scope operations on memories

`Silmaril.Machine.Memory` is the canonical deterministic partial byte range
`Nat → Option UInt8`, and `Memory.point` is its embedding into `Point UInt8`. This
module adds executable scope operations on memories, for footprints whose
membership is decidable (for example `ofInterval`, `ofFinset` or `single`):

* `restrictScope s m` reads `m` inside `s` and returns `none` outside;
* `eraseScope s m` returns `none` inside `s` and reads `m` outside;
* `overwriteScope s q p` reads `q` inside `s`, so a `none` of `q` erases there, and `p`
  outside;
* `patch q p` reads `q` where it returns a byte and `p` elsewhere.

Each has, under `Memory.point`, the meaning of the set-valued operation of
`PossibleString.Footprint.Point` (`point_overwriteScope`, …), with restriction the
canonical `PossibleString.restrict`. No second reader-to-point embedding is defined,
and nothing goes from a set-valued point back to an executable memory.

Theorems are in `Silmaril.Machine.Memory.Footprint.Thms`.
-/

@[expose] public section

namespace Silmaril.Machine.Memory

open Silmaril.PossibleString

/-- Read inside the scope; `none` outside. -/
def restrictScope (s : Footprint) [DecidablePred (· ∈ s)] (m : Memory) : Memory :=
  fun i => if i ∈ s then m i else none

/-- `none` inside the scope; read outside. -/
def eraseScope (s : Footprint) [DecidablePred (· ∈ s)] (m : Memory) : Memory :=
  fun i => if i ∈ s then none else m i

/-- Read `q` inside the scope, `none` included, and `p` outside. -/
def overwriteScope (s : Footprint) [DecidablePred (· ∈ s)] (q p : Memory) : Memory :=
  fun i => if i ∈ s then q i else p i

/-- Read `q` where it returns a byte and `p` elsewhere. -/
def patch (q p : Memory) : Memory := fun i => (q i).or (p i)

end Silmaril.Machine.Memory
