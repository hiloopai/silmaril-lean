module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs

@[expose] public section

/-! # The typed operator tree the elaborator builds

For an operator tree `e`, `e.typed c` is the `TypedInstr` that production `Elab.elabAt` returns
on `e.wax`, with cells numbered from `c` in leaf order. Each leaf `x_k` gets one fresh cell,
and a `binOp` node reuses its left operand's cell (`e.cell c`). `pushN st v k` is the store `st`
with `k` fresh roots holding `v`. `LocalsTyped s t` says that both parameters are bound in
`s` to initialized locals of type `t`. `OpTree.Additive` is the fragment of parameters, `+`,
`-` and `*`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

/-- The additive fragment: parameters, `+`, `-` and `*`. -/
def OpTree.Additive : OpTree → Prop
  | .param _ => True
  | .bin o a b => (o = .add ∨ o = .sub ∨ o = .mul) ∧ a.Additive ∧ b.Additive

def OpTree.depth : OpTree → Nat
  | .param _ => 0
  | .bin _ a b => max a.depth b.depth + 1

def OpTree.leaves : OpTree → Nat
  | .param _ => 1
  | .bin _ a b => a.leaves + b.leaves

/-- The first leaf's cell, when the cells are numbered from `c` in leaf order. -/
def OpTree.cell : OpTree → Nat → Nat
  | .param _, c => c
  | .bin _ a _, c => a.cell c

/-- The typed tree the elaborator builds, cells numbered from `c` in leaf order. -/
def OpTree.typed : OpTree → Nat → TypedInstr
  | .param k, c => .mk (.get (Convert.ident (Convert.localName k.val))) (annot #[c] Loc.dummy) {}
  | .bin o a b, c =>
    match Convert.intBinOp o with
    | some op => .mk (.binOp (Convert.L op) (a.typed c) (b.typed (c + a.leaves)))
        (annot #[a.cell c] Loc.dummy) {}
    | none => .mk .nop (annot #[] Loc.dummy) {}

/-- `k` fresh roots holding `v`. -/
def pushN (st : Store) (v : InferredType) : Nat → Store
  | 0 => st
  | k + 1 => ((pushN st v k).make v).2

/-- Both parameters are bound to initialized locals of type `t`. -/
def LocalsTyped (s : State) (t : IValType) : Prop :=
  ∀ k : Fin 2, ∃ l, s.locals.lookup (Convert.localName k.val) = some l ∧
    s.store.get l.cell = .valtype t ∧ l.cell ∉ s.uninit

end Silmaril.Wasm.Wax.Full.Decompile.Param
