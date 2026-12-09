module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab

@[expose] public section

/-! # Production elaboration of operator-tree expressions: the additive fragment

These are statements about the production dispatcher `Elab.elabAt`, run as
`((elabAt cfg n i).run env).run s`, on the decompiler's operator-tree expressions `e.wax`:

* `elabAt_get_local`: a parameter read `x_k` of a bound, initialized local of value type
  `t` returns `get x_k` with one fresh cell holding `t`. Nothing else in the state changes.
* `elabAt_binOp_num`: for `+`, `-` and `*`, if the operands elaborate to single cells both
  typed `i32` (or both `i64`), the node returns `binOp op a' b'` typed with the left cell, and
  the state is the one after the right operand (`typeBinOp` / `checkNum` do not touch the
  store).
* `elabAt_additive`: for every tree in the additive fragment (`OpTree.Additive`), every fuel
  `n ≥ e.depth`, and every state where both parameters are typed `t` (`LocalsTyped`), the
  result is exactly `e.typed s.store.nodes.size`. The state is `s` with `e.leaves` fresh
  `valtype t` roots pushed (`pushN`), which is the store-extension invariant.

**Interface for the lowering side.** The typed tree is `OpTree.typed`: cells numbered in leaf
order, each node typed with its leftmost leaf's cell, and every cell in the final store
holding `valtype t` (`pushN_get_new`).

**Not covered here:**
* The other integer operators: `and`, `or`, `xor`, the shifts, `div` and `rem` go through
  `checkInt`, which calls `Store.merge`, and preserving types there needs a union-find
  invariant. `rotl` and `rotr` are method calls handled by the call lanes.
* The entry from `elabFuncWith`: the parameter setup, `seqWith`, check position against the
  result type (which consults `cfg.checked` first), and the end-of-body checks.
* `Elab.run`, the lowering of the typed tree, and `Task.lowerTree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

theorem get_make_new (s : Store) (v : InferredType) : (s.make v).2.get (s.make v).1 = v :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab.get_make_new
    s v

theorem get_make_old (s : Store) (v : InferredType) (c : Cell) (t : IValType)
    (h : s.get c = .valtype t) : (s.make v).2.get c = .valtype t :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab.get_make_old
    s v c t h

theorem pushN_get_new (st : Store) (t : IValType) (k i : Nat) (h1 : st.nodes.size ≤ i)
    (h2 : i < st.nodes.size + k) : (pushN st (.valtype t) k).get i = .valtype t :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab.pushN_get_new
    st t k i h1 h2

theorem elabAt_get_local (cfg : Config) (n : Nat) (x : Ident) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s : State) (l : LocalInfo) (t : IValType)
    (hl : s.locals.lookup x.desc = some l) (ht : s.store.get l.cell = .valtype t)
    (hu : l.cell ∉ s.uninit) :
    ((elabAt cfg (n + 1) (.mk (.get x) info hints)).run env).run s =
      .ok (.mk (.get x) (annot #[s.store.nodes.size] info) hints,
        { s with store := (s.store.make (.valtype t)).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab.elabAt_get_local
    cfg n x info hints env s l t hl ht hu

theorem elabAt_binOp_num (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Cell) (t : IValType)
    (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul)
    (ht : t.typ = .i32 ∨ t.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype t) (htb : s2.store.get cb = .valtype t) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
      .ok (.mk (.binOp op a' b') (annot #[ca] info) hints, s2) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab.elabAt_binOp_num
    cfg n op a b info hints env s s1 s2 a' b' ca cb t hop ht ha hca hb hcb
    hta htb

theorem elabAt_additive (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) (e : OpTree) (he : e.Additive) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s t →
      ((elabAt cfg (n + 1) e.wax).run env).run s =
        .ok (e.typed s.store.nodes.size,
          { s with store := pushN s.store (.valtype t) e.leaves }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab.elabAt_additive
    cfg env t ht e he

end Silmaril.Wasm.Wax.Full.Decompile.Param
