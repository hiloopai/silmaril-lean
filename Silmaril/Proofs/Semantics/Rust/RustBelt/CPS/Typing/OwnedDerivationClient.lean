module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Client.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

theorem move_sum_derived {L : LocalCtx} : Body "return" L ["return"] [] moveSumBody := by
  let inner := Layout.sum [.unit]
  let outer := Layout.sum [inner, .unit]
  unfold moveSumBody
  apply Body.new (n := 1) (by decide)
  apply Body.letpath (rest := []) (slot := .whole (.uninit 1)) (by decide) (.var (by decide)) (.perm (.refl _))
  apply Body.sumUnit (rest := []) (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.sumMove (rest := []) (payload := inner) (variants := [inner, .unit])
    (tag := 0) (by decide) (by decide) rfl (.refl _)
  apply Body.delete (ty := .uninit 1) (rest := [(.var "tagged", .whole (.initialized outer))]) (by decide) (.perm (.swap _ _ _))
  apply Body.new (n := 2) (by decide)
  apply Body.move (ty := .initialized outer) (rest := []) (by decide) (by decide) (.refl _)
  apply Body.delete (ty := .uninit 2) (rest := [(.var "destination", .whole (.initialized outer))]) (by decide) (.perm (.swap _ _ _))
  apply Body.delete (ty := .initialized outer) (rest := []) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
