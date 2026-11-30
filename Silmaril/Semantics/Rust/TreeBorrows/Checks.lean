module

import Silmaril.Semantics.Rust.TreeBorrows.Thms
meta import Silmaril.Semantics.Rust.TreeBorrows.Defs

/-!
# Tree Borrows replay checks

Executable `#guard` regressions evaluated during elaboration for the PLDI 2025 Figure 1
fragment and §3.2 implicit-read retags (including §2.2 Examples 7 and 8). These are
concrete replay tests, distinct from the kernel-checked theorems in
`Silmaril.Semantics.Rust.TreeBorrows.Thms`.

Run with:
```sh
lake build --wfail +Silmaril.Semantics.Rust.TreeBorrows.Checks
```
-/

namespace Silmaril.Semantics.Rust.TreeBorrows

private def initial := State.initial 10

private def failsWith {α : Type} (result : Except Fault α) (expected : Fault) : Bool :=
  match result with
  | .error fault => fault == expected
  | .ok _ => false

-- A foreign read through the shared sibling preserves the mutable reservation (§2.2, Example 8).
private def foreignRead : List Action :=
  [.retag Tag.root .mutable, .retag Tag.root .shared, .read [2]]

#guard ((initial.run foreignRead).toOption.bind (fun result => result.1.permission [1])) ==
  some .reserved

#guard ((initial.run (foreignRead ++ [.write [1] 21, .read [1]])).toOption.map
    (fun (state, observations) => (state.permission [1], observations))) ==
  some (some .unique, [.retagged [1], .retagged [2], .read 10, .written, .read 21])

-- The first mutable sibling's write disables the second (§2.2, Example 7).
private def siblingWrite : List Action :=
  [.retag Tag.root .mutable, .retag Tag.root .mutable, .write [1] 13]

#guard ((initial.run siblingWrite).toOption.map (fun (state, _) =>
    (state.permission [1], state.permission [2], state.value))) ==
  some (some .unique, some .disabled, 13)

#guard failsWith (initial.run (siblingWrite ++ [.write [2] 20])) (.permissionDenied [2] .disabled)

-- Writing via a grandchild is local to its parent. Reading via that parent is
-- foreign to the grandchild, which can still read but can no longer write.
private def parentRead : List Action :=
  [.retag Tag.root .mutable, .retag [1] .mutable, .write [1, 2] 42, .read [1], .read [1, 2]]

#guard ((initial.run parentRead).toOption.map (fun (state, observations) =>
    (state.permission [1], state.permission [1, 2], observations))) ==
  some (some .unique, some .frozen, [.retagged [1], .retagged [1, 2], .written, .read 42, .read 42])

#guard failsWith (initial.run (parentRead ++ [.write [1, 2] 43])) (.permissionDenied [1, 2] .frozen)

-- A retag alone reads implicitly and can freeze a unique sibling (§3.2).
private def implicitRead : List Action :=
  [.retag Tag.root .mutable, .write [1] 21, .retag Tag.root .mutable]

#guard ((initial.run implicitRead).toOption.bind (fun result => result.1.permission [1])) ==
  some .frozen

#guard failsWith (initial.run (siblingWrite ++ [.retag [2] .mutable])) (.permissionDenied [2] .disabled)

-- A reserved child can activate only if the write is also allowed by its ancestors.
#guard failsWith (initial.run [.retag Tag.root .shared, .retag [1] .mutable, .write [1, 2] 11])
  (.permissionDenied [1] .frozen)

#guard failsWith (initial.step (.read [1])) (.unknownTag [1])

end Silmaril.Semantics.Rust.TreeBorrows
