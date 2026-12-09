module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Defs

@[expose] public section

/-! # Resolution of structured one-function bodies: the body invariant

These are the facts production resolution (`Resolve.module_`) and the Bridge read of a lowered
`i32` body. They are stated for an arbitrary body, so a structured tree model (nested value
blocks and value `if`s) needs only one induction to supply them, and that induction does not
depend on a particular copy of the model.

* `PlainNode i`: the instruction is a `local.get`, a binary operator, or an **unlabelled**
  `block` or `if`. Those are the only node kinds the body has, so the resolver records no label
  names and declares no `ref.func` targets.
* `ResolvesBody body bb`: the lowered body `body` is a fixed point of sugar expansion and passes
  its check. Under any label stack and the locals `x_0`, `x_1`, `Resolve.instrs` turns it into
  `bb` without touching the type-use state. Every pre-order node of `body` is plain, and `bb`
  carries no hints (`detachList` returns it unchanged with no hint entries).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A `local.get`, a binary operator, or an unlabelled `block` or `if`. -/
def PlainNode : Target.TInstr → Prop
  | .localGet _ | .binOp _ | .block none _ _ | .if none _ _ _ => True
  | _ => False

/-- **The body invariant** for production resolution of the one-function module. -/
structure ResolvesBody (body : List Target.TInstr) (bb : List Target.BInstr) : Prop where
  sugar : SugarExpand.instrs body = body
  check : SugarExpand.checkInstrs body = .ok ()
  resolve : ∀ (env : Resolve.Env) (ls : Resolve.Labels) (st : Resolve.TypeUses),
    env.locals = #[some "x_0", some "x_1"] → (Resolve.instrs env ls body).run st = .ok (bb, st)
  detach : ∀ n, ∃ k, Target.detachList bb n = (bb, k, [])
  plain : ∀ i ∈ Target.preorderList body, PlainNode i

end Silmaril.Wasm.Wax.Full.Decompile.Param
