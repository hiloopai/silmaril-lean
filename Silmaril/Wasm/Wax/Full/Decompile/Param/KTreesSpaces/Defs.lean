module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs

@[expose] public section

/-! # The resolver's environment for `ktreesLowered fs`, and the call-target condition

* `kenv n`: the environment production `Resolve.spaces` builds for a lowered profile module with
  `n` functions. Its type space is `[t_0, t_1]`, its function space is `fnSpace n`, and
  everything else is empty.
* `KTree.callsBelow n`: every call target of a tree is below `n`. This is what the resolver
  needs, because `$f_j` is bound only for `j < n`. It is the target-existence half of
  `KTree.callsOk`. The width half (that the callee has the caller's width) is a typing and
  validation condition, which the resolver and Bridge do not look at.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The resolver environment of a lowered profile module with `n` functions. -/
def kenv (n : Nat) : Resolve.Env :=
  { types := #[some (Convert.typeName 0), some (Convert.typeName 1)], funcs := fnSpace n }

/-- Every call target of the tree is below `n`. -/
def KTree.callsBelow {t : Silmaril.Wasm.IntType} (n : Nat) : KTree t → Bool
  | .param _ => true
  | .lit _ => true
  | .bin _ a b => a.callsBelow n && b.callsBelow n
  | .call j a b => decide (j < n) && a.callsBelow n && b.callsBelow n

end Silmaril.Wasm.Wax.Full.Decompile.Param
