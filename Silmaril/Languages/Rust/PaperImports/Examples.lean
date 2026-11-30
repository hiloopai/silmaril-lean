module

import Silmaril.Languages.Rust.PaperImports.StackedBorrows.Defs
import Silmaril.Languages.Rust.PaperImports.TreeBorrows.Defs
import Silmaril.Languages.Rust.PaperImports.RustBelt.Defs
meta import Silmaril.Languages.Rust.PaperImports.TreeBorrows.Defs

/-! # Numbered RVSDG trace examples for the Rust paper fragments -/

namespace Silmaril.Languages.Rust.PaperImports

namespace StackedBorrows

open Silmaril.Semantics.Rust.StackedBorrows

private def retags : List Action := [.retag 0, .retag 1]
private def succeeds := retags ++ [.write 2 7, .write 1 9]
private def faults := retags ++ [.write 1 9, .write 2 7, .write 0 0]

example : AdmittedTrace succeeds := rfl
example : AdmittedTrace faults := rfl

-- A child write leaves its parent usable. The reverse order pops the child's tag.
example : adapter.run (State.initial 4) succeeds =
    ([.retagged 1, .retagged 2, .wrote, .wrote], .ok ⟨9, [1, 0], 3⟩) := rfl

example : adapter.run (State.initial 4) faults =
    ([.retagged 1, .retagged 2, .wrote], .error (.noGrantingItem 2)) := rfl

end StackedBorrows

namespace TreeBorrows

open Silmaril.Semantics.Rust.TreeBorrows

private def initial := State.initial 10

private def succeeds : List Action :=
  [.retag Tag.root .mutable, .retag Tag.root .shared, .read [2], .write [1] 21, .read [1]]

private def faults : List Action :=
  [.retag Tag.root .mutable, .retag Tag.root .mutable, .write [1] 13, .write [2] 20, .read [1]]

-- A foreign read leaves a reservation that can still activate.
#guard (let (observations, outcome) := adapter.run initial succeeds
  (observations, outcome.toOption.map fun final => (final.value, final.permission [1]))) ==
  ([.retagged [1], .retagged [2], .read 10, .written, .read 21], some (21, some .unique))

-- A sibling's write disables the later write. The final read would have succeeded.
#guard (let (observations, outcome) := adapter.run initial faults
  (observations, match outcome with | .error fault => some fault | .ok _ => none)) ==
  ([.retagged [1], .retagged [2], .written], some (.permissionDenied [2] .disabled))

end TreeBorrows

namespace RustBelt

open Silmaril.Semantics.Rust.RustBelt

-- Handles 0 and 2 alias the Cell. Handle 1 names the ordinary slot.
private def initial : State := ⟨[1, 0, 1], [.ordinary 19, .cell 0]⟩
private def final : State := ⟨[1, 0, 1], [.ordinary 19, .cell 2]⟩

example : adapter.run initial [⟨2, .get⟩, ⟨0, .set 2⟩, ⟨2, .get⟩, ⟨1, .read⟩] =
    ([.value 0, .unit, .value 2, .value 19], .ok final) := rfl

-- The direct shared write faults after a legal Cell set and before the final get.
example : adapter.run initial [⟨1, .read⟩, ⟨0, .set 2⟩, ⟨1, .write 2⟩, ⟨2, .get⟩] =
    ([.value 19, .unit], .error (.writeThroughShared 1)) := rfl

end RustBelt

end Silmaril.Languages.Rust.PaperImports
