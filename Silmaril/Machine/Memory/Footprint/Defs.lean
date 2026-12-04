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
* `patchDefined q p` reads `q` where it returns a byte and `p` elsewhere.

Each has, under `Memory.point`, the meaning of the set-valued operation of
`PossibleString.Footprint.Point` (`point_overwriteScope`, …), with restriction the
canonical `PossibleString.restrict`. No second reader-to-point embedding is defined, and
no executable inverse is claimed: `Memory.determinize` and `Memory.ofPoint` are
noncomputable and are not used here.

Theorems are in `Silmaril.Machine.Memory.Footprint.Thms`.
-/

@[expose] public section

namespace Silmaril.Machine.Memory

open Silmaril.PossibleString

/-- Read inside the scope; `none` outside. -/
noncomputable def restrictScope (s : Footprint) [DecidablePred (· ∈ s)] (m : Memory) : Memory :=
  Memory.ofReader (fun i => if i ∈ s then m.readByte? i else none)

/-- `none` inside the scope; read outside. -/
noncomputable def eraseScope (s : Footprint) [DecidablePred (· ∈ s)] (m : Memory) : Memory :=
  Memory.ofReader (fun i => if i ∈ s then none else m.readByte? i)

/-- Read `q` inside the scope, `none` included, and `p` outside. -/
noncomputable def overwriteScope (s : Footprint) [DecidablePred (· ∈ s)] (q p : Memory) : Memory :=
  Memory.ofReader (fun i => if i ∈ s then q.readByte? i else p.readByte? i)

/-- Read `q` where it returns a byte and `p` elsewhere. Named apart from
`PossibleMemory.patch` (an offset copy) and `Footprint.patch` (its set-valued meaning). -/
noncomputable def patchDefined (q p : Memory) : Memory :=
  Memory.ofReader (fun i => (q.readByte? i).or (p.readByte? i))

@[simp] theorem restrictScope_readByte? (s : Footprint) [DecidablePred (· ∈ s)]
    (m : Memory) (i : Nat) :
    (restrictScope s m).readByte? i = if i ∈ s then m.readByte? i else none := rfl

@[simp] theorem eraseScope_readByte? (s : Footprint) [DecidablePred (· ∈ s)]
    (m : Memory) (i : Nat) :
    (eraseScope s m).readByte? i = if i ∈ s then none else m.readByte? i := rfl

@[simp] theorem overwriteScope_readByte? (s : Footprint) [DecidablePred (· ∈ s)]
    (q p : Memory) (i : Nat) :
    (overwriteScope s q p).readByte? i = if i ∈ s then q.readByte? i else p.readByte? i := rfl

@[simp] theorem patchDefined_readByte? (q p : Memory) (i : Nat) :
    (patchDefined q p).readByte? i = (q.readByte? i).or (p.readByte? i) := rfl

end Silmaril.Machine.Memory
