module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs

@[expose] public section

/-! # The pre-layout body facts, for bodies with nested blocks

`PreLayout.BodyFixed` includes `preorder : preorderList body = body`. That is false for any
body containing a non-empty block, since the pre-order walk lists the block's body after the
block. The module-level pre-layout proofs never use that field. `NestFixed` is `BodyFixed`
without it: the body is a fixed point of sugar expansion and of alias expansion under any alias
definitions, passes the sugar check, references no function by `ref.func`, and contains no
`(@if …)` in its pre-order.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The pre-layout body facts, without `BodyFixed.preorder`. -/
structure NestFixed (body : List Target.TInstr) : Prop where
  sugar : SugarExpand.instrs body = body
  check : SugarExpand.checkInstrs body = .ok ()
  aliases : ∀ ds : Aliases.Defs, Aliases.instrs ds body = .ok body
  refFree : Resolve.refFuncs body = []
  ifFree : ∀ id tu ls ex p, Wat.hasIfAnnotation (.func id tu ls body ex p) = false

end Silmaril.Wasm.Wax.Full.Decompile.Param
