module

import Silmaril.Semantics.Rust.RustBelt.Thms

/-!
# RustBelt `Cell` trace examples

Kernel-checked concrete examples (`rfl`) exercising `Silmaril.Semantics.Rust.RustBelt`,
including the §2.5.1 two-handle `Cell` set/get scenario and all five fault cases. These
are concrete regression tests, distinct from the general preservation theorems in
`Silmaril.Semantics.Rust.RustBelt.Thms`.

Run with:
```sh
lake build --wfail +Silmaril.Semantics.Rust.RustBelt.Tests
```
-/

namespace Silmaril.Semantics.Rust.RustBelt

-- Handles 0 and 2 alias the Cell at location 1. Handle 1 reads the ordinary word.
private def initial : State := ⟨[1, 0, 1], [.ordinary 19, .cell 0]⟩
private def final : State := ⟨[1, 0, 1], [.ordinary 19, .cell 2]⟩

-- RustBelt §2.5.1 sets through one handle and gets through its alias.
example : AdmittedTrace initial [⟨0, .set 2⟩, ⟨2, .get⟩] final [.unit, .value 2] := rfl

-- A get before the set observes the old word, and an ordinary read still sees 19.
example : run initial [⟨2, .get⟩, ⟨0, .set 2⟩, ⟨2, .get⟩, ⟨1, .read⟩] =
    .ok (final, [.value 0, .unit, .value 2, .value 19]) := rfl

-- A direct write through an ordinary shared handle rejects the trace at that action.
example : run initial [⟨1, .read⟩, ⟨0, .set 2⟩, ⟨1, .write 2⟩, ⟨3, .get⟩] =
    .error (.writeThroughShared 1) := rfl

example : step initial ⟨1, .set 2⟩ = .error (.expectedCell 1) := rfl

-- The public Cell operations are get and set.
example : step initial ⟨0, .write 2⟩ = .error (.writeThroughShared 0) := rfl
example : step initial ⟨0, .read⟩ = .error (.expectedOrdinary 0) := rfl
example : step initial ⟨1, .get⟩ = .error (.expectedCell 1) := rfl

example : step initial ⟨3, .get⟩ = .error (.unknownHandle 3) := rfl
example : step { initial with handles := [5] } ⟨0, .get⟩ = .error (.missingSlot 5) := rfl

end Silmaril.Semantics.Rust.RustBelt
