module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab

@[expose] public section

/-! # Production elaboration of `BTree` instructions, rotations included

**The induction** (`elab_bTree`). Its subject is a shaped tree `i` (`BTree.Shaped t e i`, at any
locations and hints) of depth at most `n`. The state `s` must satisfy:
* `LocalsTyped s T`: the parameters `x_0`, `x_1` are bound, initialized and typed
  `T = ⟨Convert.numType (.int t), none⟩`;
* `StoreDesc s.store`: store links point down;
* `s.reachable = true` and `s.blockArgs = #[]`, as at a statement's entry in `seqWith`.

Under those premises production `elabAt (configWith fr cd) (n + 1)` returns `e.typedAt i c`,
where `c = s.store.nodes.size`. Only the store and `seqUninit` change, and the new store:
* has exactly `e.cells` new cells;
* is `T` from `c` on (`StoreInv`), so every operand and block value cell holds `T`;
* agrees with the old store below `c`.

A block (`e.isBlk`) also elaborates in check position, by `elabCheckedAt` at the same fuel against
`T`, to the same result.

The induction goes through every operator, every block and their nesting. The cases are:
* operands at any depth, including blocks as left or right operands;
* blocks whose body is a block, where `seqWith` checks the body;
* the `IntCheckOp` operators (`/`, `%`, bitwise operators and shifts), where the elaborator merges
  the operand cells (`Store.merge`). `StoreInv` is preserved across the merge;
* the rotations `a.rotl(b)` / `a.rotr(b)`, method calls that the numeric methods lane elaborates
  (`elabAt_rot_cfg`). The receiver is elaborated first, then the argument, and the argument's
  cell is merged into the receiver's, as for an `IntCheckOp` operator. A rotation costs one
  level, like an infix operator, and makes no cell of its own. Its typed node sits at the
  callee's location with no hints.

**Shapes.** `BTree.shaped_wax_all` and `BTree.shaped_of_reloc_all` hold for every tree. The
`NoRot` forms `BTree.shaped_wax` and `BTree.shaped_of_reloc` keep their statements.

**Scope.** This is the instruction level. The function-level packaging (`elabFuncWith`) and every
lowering statement are not here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem BTree.cell_range (e : BTree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.cells :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.cell_range e c

theorem BTree.typedAt_cells {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) (c : Nat) : (e.typedAt i c).info.cells = #[e.cell c] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.typedAt_cells h c

/-! ### Statement facts of a shaped tree

These are the facts `seqWith` reads of a statement. They are stable public statements, so later
lanes need no `cases`/`induction` on `BTree.Shaped` of their own. -/

/-- A shaped tree has no hole event. -/
theorem BTree.holeEvents_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : (holeEvents i).filter (·.1) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.holeEvents_shaped h

/-- A shaped tree is trailing-classified (`classifyTrailing`) exactly when it is a block. -/
theorem BTree.classifyTrailing_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : classifyTrailing i.desc = e.isBlk :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.classify_shaped h

/-- A shaped tree is a nested block (`Control.nestedBlock`) exactly when it is a block. -/
theorem BTree.nestedBlock_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : Control.nestedBlock i.desc = e.isBlk :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.nested_shaped h

/-- A shaped tree takes no block arguments off the stack. -/
theorem BTree.statementArgs_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : statementArgs 0 i.desc = 0 :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.statementArgs_shaped h

/-- A shaped tree is not stack-polymorphic. -/
theorem BTree.stackPolymorphic_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : stackPolymorphic i.desc = false :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.stackPolymorphic_shaped h

/-- A shaped tree is not an inline statement. -/
theorem BTree.inlineStatement_shaped {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (h : BTree.Shaped t e i) : inlineStatement i.desc = false :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.inlineStatement_shaped h

/-- A rotation-free tree's Wax is shaped. -/
theorem BTree.shaped_wax (t : Silmaril.Wasm.IntType) (e : BTree) (he : e.NoRot = true) :
    BTree.Shaped t e (e.wax t) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.shaped_wax t e he

/-- An instruction equal to a rotation-free tree's Wax up to locations is shaped. -/
theorem BTree.shaped_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (e : BTree)
    (he : e.NoRot = true) (i : Instr Loc) (h : relocInstr l i = relocInstr l (e.wax t)) :
    BTree.Shaped t e i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.shaped_of_reloc l t e he i h

/-- Every tree's Wax is shaped, rotations included. -/
theorem BTree.shaped_wax_all (t : Silmaril.Wasm.IntType) (e : BTree) :
    BTree.Shaped t e (e.wax t) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.shaped_wax_all t e

/-- An instruction equal to any tree's Wax up to locations is shaped, rotations included. -/
theorem BTree.shaped_of_reloc_all (l : Loc) (t : Silmaril.Wasm.IntType) (e : BTree)
    (i : Instr Loc) (h : relocInstr l i = relocInstr l (e.wax t)) : BTree.Shaped t e i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.shaped_of_reloc_all l t e i h

/-- The value cell of `e` holds `T` in a store that is `T` from `c` on and has `e`'s cells. -/
theorem BTree.get_cell (e : BTree) (st : Store) (c : Nat) (T : IValType)
    (hi : StoreInv st c T) (hsz : st.nodes.size = c + e.cells) :
    st.get (e.cell c) = .valtype T :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.get_cell e st c T hi hsz

/-- **The `BTree` induction**, in synthesis position and, for a block, check position. -/
theorem elab_bTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s ⟨Convert.numType (.int t), none⟩ →
      StoreDesc s.store → s.reachable = true → s.blockArgs = #[] →
      ∃ st' su,
        ((elabAt (configWith fr cd) (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st', seqUninit := su }) ∧
        (e.isBlk = true →
          ((elabCheckedAt (configWith fr cd) (n + 1) ⟨Convert.numType (.int t), none⟩ i).run
            env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st', seqUninit := su })) ∧
        st'.nodes.size = s.store.nodes.size + e.cells ∧
        StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElab.elab_shaped fr cd env t hsh

end Silmaril.Wasm.Wax.Full.Decompile.Param
