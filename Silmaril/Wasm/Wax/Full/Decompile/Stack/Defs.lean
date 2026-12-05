module

public import Silmaril.Wasm.Wax.Full.Decompile.Fold.Defs
public import Silmaril.Wasm.Validation.Check.Validate

@[expose] public section

/-! # Typed operand counts for expression recovery

`Fold.fold` needs, for each instruction, how many operands it consumes and how many results
it produces. Both depend on the context and on the operand stack. The operand count of
`call f` comes from `f`'s type, and `br l` consumes the label's values. After `unreachable`,
`br` or `return`, the stack is polymorphic. This file computes them with the repository's
validator: one step of `Validation.checkInstr` (with the validator's own oracles
`atomC`/`tyOkC`), threaded through a state holding the context, the concrete operand types
and the polymorphic flag, as `Validation.checkSeq` threads them.

* a normal step `normal n xs out` consumes `n` values and produces `out.length` values;
* a stack-polymorphic step `poly t₁` (`unreachable`, `br`, `br_table`, `return`, `throw`,
  `throw_ref`, tail calls) consumes `t₁.length` values and produces none; reading continues
  in polymorphic mode, where missing operands are the validator's `BOT` padding;
* a rejected step (which cannot happen in a valid body) is read as consuming nothing.

These counts decide only how much nesting is recovered. `fold` is inverted by `flatten`
whatever they are (`Fold.Thms`).

`moduleContext?` rebuilds the module context of `Validation.checkModule?` with the default
checkers, and `foldFunc?` reads one function body in the context of its locals, labels and
return type.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Stack

open Silmaril.Wasm Silmaril.Wasm.Validation
open Silmaril.Wasm.Wax.Full.Decompile.Fold

/-- The validator's view of a point in a body. -/
structure State where
  ctx : Context
  stack : List CValType
  poly : Bool

/-- One validator step: the arity of `i` and the following state. -/
def step (s : State) (i : Instr) : Arity × State :=
  match checkInstr atomC tyOkC s.ctx (padStack (padFor s.ctx s.poly i) s.stack) i with
  | some (.normal n xs out) =>
    (⟨n, out.length⟩,
      ⟨s.ctx.initLocals xs, s.stack.take (s.stack.length - n) ++ out, s.poly⟩)
  | some (.poly t₁) => (⟨t₁.length, 0⟩, ⟨s.ctx, [], true⟩)
  | none => (⟨0, 0⟩, s)

/-- The state at the start of a structured body: the block's parameters on the stack, and
the label of the block (its results; its parameters for `loop`). -/
def body (s : State) (i : Instr) (_k : Nat) : State :=
  match i with
  | .block bt _ | .if_ bt _ _ | .tryTable bt _ _ =>
    match CheckInstrs.blockType? tyOkC s.ctx bt with
    | some (t₁, t₂) => ⟨s.ctx.withLabel t₂, t₁, false⟩
    | none => s
  | .loop bt _ =>
    match CheckInstrs.blockType? tyOkC s.ctx bt with
    | some (t₁, _) => ⟨s.ctx.withLabel t₁, t₁, false⟩
    | none => s
  | _ => s

/-- The typed oracle. -/
def oracle : Oracle State := ⟨step, body⟩

/-- The module context `C` of `checkModule? defaultCheckers` (the context function bodies are
checked in), when the module-level checks that build it succeed. -/
def moduleContext? (m : Module) : Option Context := do
  let K := defaultCheckers
  let dts ← K.types? {} m.types
  let xtI ← m.imports.mapM (K.import? { types := dts })
  let fdts ← m.funcs.mapM (fun f => ({ types := dts } : Context).type? f.type)
  let C' := moduleCtx' m dts xtI fdts
  let jts ← m.tags.mapM (K.tag? C')
  let gts ← K.globals? C' m.globals
  let tts ← m.tables.mapM (K.table? C')
  let rts := m.elems.map fun e => C'.closeRef e.type
  pure (moduleCtx m C' xtI jts gts tts rts)

/-- The state at the start of the body of `f` in module context `C`: the context of
`Func_ok` (parameters and locals, the result label, the return type) and an empty stack. -/
def funcState? (C : Context) (f : Func) : Option State := do
  let d ← C.type? f.type
  match d.expand? with
  | some (.func ps rs) =>
    let lts ← localsCheck? tyOkC C f.locals
    pure ⟨C.funcBody ps.toList rs.toList lts, [], false⟩
  | _ => none

/-- Read the body of `f` as a forest. -/
def foldFunc? (C : Context) (f : Func) : Option (List Term) :=
  (funcState? C f).map fun s => fold oracle s f.body

/-- Read every function body of `m`. -/
def foldModule? (m : Module) : Option (List (List Term)) := do
  let C ← moduleContext? m
  m.funcs.mapM (foldFunc? C)

end Silmaril.Wasm.Wax.Full.Decompile.Stack
