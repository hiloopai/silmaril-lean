module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteElabFunc

/-! # Production `elabFuncWith` on the all-`i32` top-level `if` (I2 function packaging)

This is the function-level packaging of `elab_ite_bTree` (`IteElab`, #9517) for the shared I0 model
(`IteTopModel`, #9510). The function is `run(x_0: i32, x_1: i32) -> i32`, with
`T = Convert.numType (.int .i32)`. Its body is the one unlabelled result-valued statement
`if ic => T { ia } else { ib }`. The configuration is the production `configWith fr cd`, at
production `dispatchFuel`.

**Fuel.** The body is the trailing statement, so it is checked, and production runs the check
dispatcher at `99998 + 2`. `elab_ite_bTree` then needs `max c.depth (max a.depth b.depth) + 1 ≤
99998`, which is exactly `iDepth c a b ≤ 99998`, i.e. `iDepth c a b + 2 ≤ dispatchFuel`.

**The contract for I4.** `Elab.run` returns the one typed node
`.if_ none ⟨[], [T]⟩ c' ⟨[a'], tl⟩ (some ⟨[b'], el⟩)` annotated `#[3 + c.cells]` at `info` with the
source `hints`, where:
* `c' = c.typedAt ic 3`;
* `a' = a.typedAt ia (3 + c.cells + 1)`;
* `b' = b.typedAt ib (3 + c.cells + 1 + a.cells)`.

The final store has:
* the parameters and the result in cells `0, 1, 2`, all roots `T`;
* the condition's cells from 3, the `if`'s result cell `3 + c.cells`, then the then-branch's and
  the else-branch's cells: `c.cells + 1 + a.cells + b.cells` new cells, all `T` (`StoreInv st 3 T`).

There are no declared locals, so elaboration makes no temporaries. `iteNode`/`iteTyped` name the
source and typed node (both `abbrev`s, so they unfold to the forms above).

* `elabFuncWith_ite`: **located inputs**. The three subtrees are `BTree.Shaped .i32`, at any
  locations and hints.
* `iteNode_of_reloc`, `elabFuncWith_ite_of_reloc`: **up to locations**. A body statement equal to
  `iWax c a b` up to locations is such an `if` node, and given `iNoRot c a b`, the packaging
  applies.
* `located_of_sameUpToLoc`: **the driver input**. A module `SameUpToLoc` with
  `boundModuleAst .i32 [iWax c a b]` (`ast_i`) is `boundModuleAstAt .i32 ls [i]` with
  `relocInstr ⟨0, 0⟩ i = relocInstr ⟨0, 0⟩ (iWax c a b)`.

**Proof discipline.** It uses `elab_ite_bTree`, `BTree.shaped_of_reloc`, #9527's statement facts
(`BTree.holeEvents_shaped`) and the `BTreeElabFunc` entry helpers. There is no `cases` or
induction on `BTree.Shaped`/`NoHints`.

**Not here.** Lowering of the typed node (I3), the I4 driver, parsing, rotations and `i64`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteElabFunc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The source `if` node `if ic => i32 { ia } else { ib }`. -/
abbrev iteNode (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints) : Instr Loc :=
  .mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info hints

/-- Its typed node, with the condition numbered from `c0`. -/
abbrev iteTyped (c a b : BTree) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
    (c0 : Nat) : TypedInstr :=
  .mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ (c.typedAt ic c0)
      ⟨[a.typedAt ia (c0 + c.cells + 1)], tl⟩
      (some ⟨[b.typedAt ib (c0 + c.cells + 1 + a.cells)], el⟩))
    (annot #[c0 + c.cells] info) hints

/-- **Function level, located inputs.** -/
theorem elabFuncWith_ite (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    {c a b : BTree} {ic ia ib : Instr Loc} (hc : BTree.Shaped .i32 c ic)
    (ha : BTree.Shaped .i32 a ia) (hb : BTree.Shaped .i32 b ib) (tl el info : Loc) (hints : Hints)
    (hd : iDepth c a b ≤ 99998) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [iteNode ic ia ib tl el info hints] loc none) =
        .ok ([iteTyped c a b ic ia ib tl el info hints 3], st) ∧
      st.nodes.size = 3 + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int .i32), none⟩)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElabFunc.elabFuncWith_ite fr cd fenv hc ha hb tl el info
    hints hd loc x0 x1 hx0 hx1

/-- A statement equal to `iWax c a b` up to locations is an `if` node over relocation-equal
subtrees. -/
theorem iteNode_of_reloc (l : Loc) (c a b : BTree) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l (iWax c a b)) :
    ∃ ic ia ib tl el info hints, i = iteNode ic ia ib tl el info hints ∧
      relocInstr l ic = relocInstr l (c.wax .i32) ∧ relocInstr l ia = relocInstr l (a.wax .i32) ∧
      relocInstr l ib = relocInstr l (b.wax .i32) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElabFunc.iteNode_of_reloc l c a b i h

/-- **Function level, up to locations.** -/
theorem elabFuncWith_ite_of_reloc (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (c a b : BTree) (hr : iNoRot c a b = true) (hd : iDepth c a b ≤ 99998)
    (loc l : Loc) (i : Instr Loc) (hi : relocInstr l i = relocInstr l (iWax c a b))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ ic ia ib tl el info hints st, i = iteNode ic ia ib tl el info hints ∧
      Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [i] loc none) =
        .ok ([iteTyped c a b ic ia ib tl el info hints 3], st) ∧
      st.nodes.size = 3 + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int .i32), none⟩)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElabFunc.elabFuncWith_ite_of_reloc fr cd fenv c a b hr hd
    loc l i hi x0 x1 hx0 hx1

/-- **The driver input**: a module equal to `boundModuleAst .i32 [iWax c a b]` up to locations. -/
theorem located_of_sameUpToLoc (c a b : BTree) (p : Module Loc)
    (h : SameUpToLoc p (boundModuleAst .i32 [iWax c a b])) :
    ∃ ls i, p = boundModuleAstAt .i32 ls [i] ∧
      relocInstr ⟨0, 0⟩ i = relocInstr ⟨0, 0⟩ (iWax c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElabFunc.located_of_sameUpToLoc c a b p h

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteElabFunc
