module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs

@[expose] public section

/-! # `STree` elaboration: the Wax expression, shapes, typed trees and cell numbering

`STree` (`Param/STree/Defs`) is the shared all-`i32` model with value blocks and value `if`s nested
at any depth. These definitions describe the Wax expression the decompiler gives one, and what
the production elaborator builds for it. They generalize `BTreeElab` (EBlock `BTree`) and the
top-level `if` of `IteElabFunc`.

* `STree.wax e`: the Wax expression. Leaves, operators (rotations as method calls, `binBody`) and
  blocks are `BTree.wax`'s at `.i32`. An `if` is `iWax`'s node:
  `if c => i32 { a } else { b }`, with no label, no parameters and the one result `i32`.
* `STree.Shaped e i`: `i` has the shape of `e.wax`, at any locations and hints.
* `STree.typedAt e i c`: the typed tree, with fresh cells numbered from `c` in elaboration
  order. Leaves, operators and blocks number as `BTree.typedAt`. An `if` numbers its condition
  from `c`, then takes its result cell `c + c.cells`, then numbers its then-branch from
  `c + c.cells + 1` and its else-branch after that (`IteElabFunc.iteTyped`).
* `STree.cells e`: how many cells that is. `STree.cell e c`: the cell of `e`'s value.
* `STree.depth e`: the dispatcher fuel `e` needs beyond one. Operators and blocks cost one level.
  An `if` costs **two**: no check mode handles a declared-result `if`, so in check position
  production runs `elabAt` one level down and then checks the result (`elabCheckedAt_ite`).
* `STree.isNest e`: `e` is a block or an `if`. Production elaborates exactly these in check
  position when they trail a block or branch (`classifyTrailing`).
* `STreeRuns m env s r k`: the run `m` from `s` returns `r`, changes only the store and
  `seqUninit`, adds exactly `k` cells, keeps the cells below the old size, and leaves every new
  root `i32` (`StoreInv`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The decompiled Wax expression of an `STree`. -/
def STree.wax : STree → Instr Loc
  | .local k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .bin o a b => binBody o a.wax b.wax
  | .blk e => Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ (Convert.L [e.wax]))
  | .ite c a b => Convert.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ c.wax
      (Convert.L [a.wax]) (some (Convert.L [b.wax])))

/-- The `STree` of an EBlock `BTree` (no `if`). -/
def BTree.toS : BTree → STree
  | .local k => .local k
  | .bin o a b => .bin o a.toS b.toS
  | .blk e => .blk e.toS

/-- `i` has the shape of `e.wax`, at any locations and hints. -/
inductive STree.Shaped : STree → Instr Loc → Prop
  | «local» (k : Fin 2) (x : Ident) (info : Loc) (hints : Hints)
      (hx : x.desc = Convert.localName k.val) :
      STree.Shaped (.local k) (.mk (.get x) info hints)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : STree) (op : Located BinOp) (ia ib : Instr Loc)
      (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = some op.desc)
      (ha : STree.Shaped a ia) (hb : STree.Shaped b ib) :
      STree.Shaped (.bin o a b) (.mk (.binOp op ia ib) info hints)
  | rot (o : Silmaril.Wasm.IntBinOp) (a b : STree) (m : Ident) (finfo : Loc) (fhints : Hints)
      (ia ib : Instr Loc) (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = none)
      (hm : m.desc = rotName o) (ha : STree.Shaped a ia) (hb : STree.Shaped b ib) :
      STree.Shaped (.bin o a b)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)
  | blk (e : STree) (ie : Instr Loc) (bl : Loc) (info : Loc) (hints : Hints)
      (he : STree.Shaped e ie) :
      STree.Shaped (.blk e)
        (.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ ⟨[ie], bl⟩) info hints)
  | ite (c a b : STree) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
      (hc : STree.Shaped c ic) (ha : STree.Shaped a ia) (hb : STree.Shaped b ib) :
      STree.Shaped (.ite c a b)
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
          info hints)

/-- The number of cells the elaborator makes: one per leaf, block and `if`. -/
def STree.cells : STree → Nat
  | .local _ => 1
  | .bin _ a b => a.cells + b.cells
  | .blk e => e.cells + 1
  | .ite c a b => c.cells + 1 + a.cells + b.cells

/-- The cell of `e`'s value, when `e`'s cells are numbered from `c0`. -/
def STree.cell : STree → Nat → Nat
  | .local _, c0 => c0
  | .bin _ a _, c0 => a.cell c0
  | .blk _, c0 => c0
  | .ite c _ _, c0 => c0 + c.cells

/-- The dispatcher fuel beyond one: operators and blocks add one level, an `if` two. -/
def STree.depth : STree → Nat
  | .local _ => 0
  | .bin _ a b => max a.depth b.depth + 1
  | .blk e => e.depth + 1
  | .ite c a b => max c.depth (max a.depth b.depth) + 2

/-- A block or an `if`. -/
def STree.isNest : STree → Bool
  | .blk _ | .ite .. => true
  | _ => false

/-- The typed tree the elaborator builds for a shaped `i`, with cells numbered from `c0`. -/
def STree.typedAt : STree → Instr Loc → Nat → TypedInstr
  | .local _, .mk (.get x) info hints, c0 => .mk (.get x) (annot #[c0] info) hints
  | .bin _ a b, .mk (.binOp op ia ib) info hints, c0 =>
    .mk (.binOp op (a.typedAt ia c0) (b.typedAt ib (c0 + a.cells))) (annot #[a.cell c0] info)
      hints
  | .bin _ a b, .mk (.call (.mk (.structGet ia m) finfo _) [ib]) _ _, c0 =>
    .mk (.call (.mk (.structGet (a.typedAt ia c0) m) (annot #[] finfo) {})
        [b.typedAt ib (c0 + a.cells)])
      (annot #[a.cell c0] finfo) {}
  | .blk e, .mk (.block l typ ⟨[ie], bl⟩) info hints, c0 =>
    .mk (.block l typ ⟨[e.typedAt ie (c0 + 1)], bl⟩) (annot #[c0] info) hints
  | .ite c a b, .mk (.if_ l typ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info hints, c0 =>
    .mk (.if_ l typ (c.typedAt ic c0) ⟨[a.typedAt ia (c0 + c.cells + 1)], tl⟩
        (some ⟨[b.typedAt ib (c0 + c.cells + 1 + a.cells)], el⟩))
      (annot #[c0 + c.cells] info) hints
  | _, _, _ => .mk .nop (annot #[] Loc.dummy) {}

/-- The run `m` from `s` returns `r`, changes only the store and `seqUninit`, adds exactly `k`
cells, keeps the old cells, and every new root is `i32`. -/
def STreeRuns (m : ElabM TypedInstr) (env : ModuleEnv) (s : State) (r : TypedInstr) (k : Nat) :
    Prop :=
  ∃ st' su, (m.run env).run s = .ok (r, { s with store := st', seqUninit := su }) ∧
    st'.nodes.size = s.store.nodes.size + k ∧
    StoreInv st' s.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
    ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]?

end Silmaril.Wasm.Wax.Full.Decompile.Param
