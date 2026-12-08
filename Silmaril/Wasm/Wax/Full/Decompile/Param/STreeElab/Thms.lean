module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab

@[expose] public section

/-! # Production elaboration of nested `STree` instructions, rotations included

**The induction** (`elab_sTree`). Its subject is a shaped tree `i` (`STree.Shaped e i`, at any
locations and hints): leaves, integer operators (rotations included), value blocks and value
`if`s, **nested at any depth**. That includes an `if` inside a block, inside a branch, or as
another `if`'s condition. For every fuel `n ≥ e.elabDepth`, the state `s` must satisfy:
* `LocalsTyped s T`, with `T = ⟨Convert.numType (.int .i32), none⟩`: the parameters `x_0`, `x_1`
  are bound, initialized and typed `T`;
* `StoreDesc s.store`: store links point down;
* `s.reachable = true` and `s.blockArgs = #[]`, as at a statement's entry in `seqWith`.

Under those premises, production `elabAt (configWith fr cd) (n + 1)` returns `e.typedAt i c`,
with `c = s.store.nodes.size` (`STreeRuns`):
* only the store and `seqUninit` change;
* the new store has exactly `e.cells` new cells, all `T` (`StoreInv`);
* the cells below `c` are unchanged.

A block or `if` (`e.isNest`) also elaborates in **check position**, by `elabCheckedAt` at the same
`n + 1` against `T`, to the same typed tree and the same store facts. These are the trees
production checks when they trail a block or a branch.

**Fuel.** There is no fixed cap: the statement holds at the dispatcher's own `n + 1` for every
`n ≥ e.elabDepth`. An `if` costs two levels in `STree.elabDepth`, because no check mode handles a
declared-result `if`: in check position production runs `elabAt` one level down and then checks
the result (#9517's `elabCheckedAt_ite`).

**The proof.**
* Leaves, operators and rotations follow `BTreeElab`'s induction.
* Blocks use #9445's `elabAt_block` / `elabCheckedAt_block`.
* An `if` composes #9517's seam `elabAt_ite` with the hypotheses for its condition and branches.

The step lemmas are reused from their public headers. The `seqWith` and state-folding steps are
restated in the proof module.

**Shapes.** `STree.shaped_wax` and `STree.shaped_of_reloc` hold for every tree, rotations
included. `BTree.toS` embeds EBlock `BTree`. On it, and on the top-level `if`, `STree.wax` is
exactly `BTree.wax .i32` and `iWax` (`STree.wax_toS`, `STree.iWax_toS`).

**Scope.** This is the instruction level. The function-level packaging (`elabFuncWith`), lowering
and every semantic claim are not here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem STree.cell_range (e : STree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.cells :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.cell_range e c

theorem STree.typedAt_cells {e : STree} {i : Instr Loc} (h : STree.Shaped e i) (c : Nat) :
    (e.typedAt i c).info.cells = #[e.cell c] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.typedAt_cells h c

/-! ### Statement facts of a shaped tree -/

/-- A shaped tree has no hole event. -/
theorem STree.holeEvents_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    (holeEvents i).filter (·.1) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.holeEvents_shaped h

/-- A shaped tree is trailing-classified exactly when it is a block or an `if`. -/
theorem STree.classifyTrailing_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    classifyTrailing i.desc = e.isNest :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.classify_shaped h

/-- A shaped tree is a nested block (`Control.nestedBlock`) exactly when it is a block or an
`if`. -/
theorem STree.nestedBlock_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    Control.nestedBlock i.desc = e.isNest :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.nested_shaped h

/-- A shaped tree takes no block arguments off the stack. -/
theorem STree.statementArgs_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    statementArgs 0 i.desc = 0 :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.statementArgs_shaped h

/-- A shaped tree is not stack-polymorphic. -/
theorem STree.stackPolymorphic_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    stackPolymorphic i.desc = false :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.stackPolymorphic_shaped h

/-- A shaped tree is not an inline statement. -/
theorem STree.inlineStatement_shaped {e : STree} {i : Instr Loc} (h : STree.Shaped e i) :
    inlineStatement i.desc = false :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.inlineStatement_shaped h

/-! ### Shapes and the embedded fragment -/

/-- Every tree's Wax is shaped, rotations included. -/
theorem STree.shaped_wax (e : STree) : STree.Shaped e e.wax :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.shaped_wax e

/-- An instruction equal to any tree's Wax up to locations is shaped, rotations included. -/
theorem STree.shaped_of_reloc (l : Loc) (e : STree) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l e.wax) : STree.Shaped e i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.shaped_of_reloc l e i h

/-- On EBlock `BTree`, `STree.wax` is `BTree.wax .i32`. -/
theorem STree.wax_toS (e : BTree) : e.toS.wax = e.wax .i32 :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.wax_toS e

/-- On the top-level `if` model, `STree.wax` is `iWax`. -/
theorem STree.iWax_toS (c a b : BTree) : (STree.ite c.toS a.toS b.toS).wax = iWax c a b :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.iWax_toS c a b

/-- The value cell of `e` holds `U` in a store that is `U` from `c` on and has `e`'s cells. -/
theorem STree.get_cell (e : STree) (st : Store) (c : Nat) (U : IValType)
    (hi : StoreInv st c U) (hsz : st.nodes.size = c + e.cells) :
    st.get (e.cell c) = .valtype U :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.get_cell e st c U hi hsz

/-! ### The induction -/

/-- **The `STree` induction**, in synthesis position and, for a block or `if`, check position. -/
theorem elab_sTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) :
    ∀ n, e.elabDepth ≤ n → ∀ s, LocalsTyped s ⟨Convert.numType (.int .i32), none⟩ →
      StoreDesc s.store → s.reachable = true → s.blockArgs = #[] →
      STreeRuns (elabAt (configWith fr cd) (n + 1) i) env s
          (e.typedAt i s.store.nodes.size) e.cells ∧
        (e.isNest = true →
          STreeRuns (elabCheckedAt (configWith fr cd) (n + 1)
              ⟨Convert.numType (.int .i32), none⟩ i) env s
            (e.typedAt i s.store.nodes.size) e.cells) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.elab_shaped fr cd env hsh

/-- **A branch or block body `[i]`** with trailing type `T`, at fuel `m + 1`: a block or `if` is
checked, anything else synthesized. Production runs the `if` branches and a synthesis-position
block's body this way. -/
theorem seqWith_sTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (m : Nat) (hd : e.elabDepth ≤ m)
    (X : State) (hs : LocalsTyped X ⟨Convert.numType (.int .i32), none⟩)
    (hds : StoreDesc X.store) :
    ∃ st', ((seqWith (elabAt (configWith fr cd) (m + 1)) [i]
        (some (⟨Convert.numType (.int .i32), none⟩, elabCheckedAt (configWith fr cd) (m + 1)))).run
          env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.seqWith_st fr cd env hsh m
    (Proofs.Wasm.Wax.Full.Decompile.ParamSTreeElab.elab_shaped fr cd env hsh m hd) X hs hds

end Silmaril.Wasm.Wax.Full.Decompile.Param
