module

public import Silmaril.Prelude.PossibleString.Footprint.Point.Defs

/-!
# Executable views of footprint operations

A deterministic partial reader `m : Nat → Option α` is the executable counterpart of
a point: `ofReader m` is its set-valued view, with `{x}` where `m` returns `some x`
and `∅` where it returns `none`. Machine byte memories are the `UInt8` instance of
such readers; this module is generic in the value type and defines no memory type.

The operations below are executable when membership of the scope is decidable
(for example `ofInterval`, `ofFinset` or `single`). Each one has the same set-valued
view as the corresponding `Point` operation (`ofReader_overwriteReader`, …):

* `restrictReader s m` and `eraseReader s m` return `none` outside or inside `s`;
* `overwriteReader s q p` reads `q` inside `s`, so `none` from `q` erases there;
* `patchReader q p` reads `q` where it returns `some` and `p` elsewhere.

The converse direction is not provided: a set-valued point carries no executable
reader.

Theorems are in `Silmaril.Prelude.PossibleString.Footprint.Exec.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString.Footprint

universe u

variable {α : Type u}

/-- The set-valued view of a deterministic partial reader. -/
def ofReader (m : Nat → Option α) : Point α := fun i => {x | m i = some x}

/-- Read inside the scope; `none` outside. -/
def restrictReader (s : Footprint) [DecidablePred (· ∈ s)] (m : Nat → Option α) :
    Nat → Option α :=
  fun i => if i ∈ s then m i else none

/-- `none` inside the scope; read outside. -/
def eraseReader (s : Footprint) [DecidablePred (· ∈ s)] (m : Nat → Option α) :
    Nat → Option α :=
  fun i => if i ∈ s then none else m i

/-- Read `q` inside the scope, `none` included, and `p` outside. -/
def overwriteReader (s : Footprint) [DecidablePred (· ∈ s)] (q p : Nat → Option α) :
    Nat → Option α :=
  fun i => if i ∈ s then q i else p i

/-- Read `q` where it returns a value and `p` elsewhere. -/
def patchReader (q p : Nat → Option α) : Nat → Option α := fun i => (q i).or (p i)

end Silmaril.PossibleString.Footprint
