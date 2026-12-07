module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs

@[expose] public section

/-! # `KTree` bodies at arbitrary source locations, and the typed tree elaboration builds

* `KTree.Plain c`: `c` has no literal. Its leaves are parameters, and its inner nodes are infix
  operators, the rotations `a.rotl(b)` / `a.rotr(b)` (numeric method calls) and direct calls.
  This is the fragment the body theorems cover so far.
* `KTree.Shaped c i`: `i` is `c.wax` with arbitrary locations, on every node, identifier and
  operator, and arbitrary hints, except that a direct call carries no `targets` hint. So `i` may
  come from a parse.
* `KTree.elabDepth c`: the fuel the production dispatcher spends on `c`. An infix or rotation
  level costs one unit (`elabAt`). A call level costs two, because each argument goes through
  `elabCheckedAt` and then `elabAt`.
* `KTree.cellCount c` is the number of inference cells elaboration makes: one per parameter read
  and one per call result. `KTree.cell c k` is the root's cell when the cells are numbered from
  `k` in elaboration order. A parameter has its own cell. An infix or rotation node has its left
  operand's cell. A call has its fresh result cell, made after both arguments. The literal
  entries (`litDepth`, `litCells`) follow production. An `i32` literal is one flexible cell, and a
  negation reuses it. An `i64` literal is ascribed (`e : i64`), which makes a second cell for the
  result.
* `KTree.typedAt c i k`: the typed tree production elaboration returns for a shaped `i`. It keeps
  `i`'s locations and hints, with cells numbered from `k`. A call's callee is `get f` with no
  cells, which `Lower.Calls.classifyTyped` reads as a direct call. A rotation is the numeric
  methods lane's node: `.call (.structGet a' m) [b']`, located at the method's location (the
  callee's), with no hints, as `Methods.elabMethod` builds it.
* `KFnElabs cfg E i f name L typed store`: the elaboration half of the per-function equation
  `KFnLowers` (#9208), with the same `match` on `kfnAt i f name L`. Production
  `elabFuncWith cfg` on the located field's parameters, results, body, location and label, run in
  `E` without globals, returns `(typed, store)`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

variable {t : Silmaril.Wasm.IntType}

/-- No literal. -/
def KTree.Plain : KTree t → Prop
  | .param _ => True
  | .lit _ => False
  | .bin _ a b => a.Plain ∧ b.Plain
  | .call _ a b => a.Plain ∧ b.Plain

/-- The dispatcher fuel a literal `litWax t b` needs below its own unit: one for a negation, and
one for the `i64` ascription. -/
def litDepth : (t : Silmaril.Wasm.IntType) → BitVec t.width → Nat
  | .i32, b => if b.toInt < 0 then 1 else 0
  | .i64, b => if b.toInt < 0 then 2 else 1

/-- The cells a literal makes: the literal's own, and for `i64` the ascription's result. -/
def litCells : Silmaril.Wasm.IntType → Nat
  | .i32 => 1
  | .i64 => 2

/-- The dispatcher fuel the tree needs below the root's own unit. -/
def KTree.elabDepth : KTree t → Nat
  | .param _ => 0
  | .lit b => litDepth t b
  | .bin _ a b => max a.elabDepth b.elabDepth + 1
  | .call _ a b => max a.elabDepth b.elabDepth + 2

/-- The number of cells elaboration makes. -/
def KTree.cellCount : KTree t → Nat
  | .param _ => 1
  | .lit _ => litCells t
  | .bin _ a b => a.cellCount + b.cellCount
  | .call _ a b => a.cellCount + b.cellCount + 1

/-- The root's cell, with cells numbered from `k`. -/
def KTree.cell : KTree t → Nat → Nat
  | .param _, k => k
  | .lit _, k => k + litCells t - 1
  | .bin _ a _, k => a.cell k
  | .call _ a b, k => k + a.cellCount + b.cellCount

/-- `i` is `c.wax` with arbitrary locations and hints (no `targets` hint on a call). -/
inductive KTree.Shaped : KTree t → Instr Loc → Prop
  | param (k : Fin 2) (x : Ident) (info : Loc) (hints : Hints)
      (hx : x.desc = Convert.localName k.val) :
      KTree.Shaped (.param k) (.mk (.get x) info hints)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : KTree t) (op : Located BinOp) (ia ib : Instr Loc)
      (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = some op.desc)
      (ha : KTree.Shaped a ia) (hb : KTree.Shaped b ib) :
      KTree.Shaped (.bin o a b) (.mk (.binOp op ia ib) info hints)
  | rot (o : Silmaril.Wasm.IntBinOp) (a b : KTree t) (m : Ident) (finfo : Loc) (fhints : Hints)
      (ia ib : Instr Loc) (info : Loc) (hints : Hints) (hrot : o = .rotl ∨ o = .rotr)
      (hm : m.desc = if o == .rotl then "rotl" else "rotr")
      (ha : KTree.Shaped a ia) (hb : KTree.Shaped b ib) :
      KTree.Shaped (.bin o a b) (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)
  | call (j : Nat) (a b : KTree t) (f : Ident) (cinfo : Loc) (chints : Hints) (ia ib : Instr Loc)
      (info : Loc) (hints : Hints) (hf : f.desc = Convert.funcName j)
      (htg : hints.targets = none) (ha : KTree.Shaped a ia) (hb : KTree.Shaped b ib) :
      KTree.Shaped (.call j a b) (.mk (.call (.mk (.get f) cinfo chints) [ia, ib]) info hints)

/-- The typed tree for a shaped `i`, keeping `i`'s locations and hints, cells numbered from `k`. -/
def KTree.typedAt : KTree t → Instr Loc → Nat → TypedInstr
  | .param _, .mk (.get x) info hints, k => .mk (.get x) (annot #[k] info) hints
  | .bin _ a b, .mk (.binOp op ia ib) info hints, k =>
    .mk (.binOp op (a.typedAt ia k) (b.typedAt ib (k + a.cellCount))) (annot #[a.cell k] info)
      hints
  | .bin _ a b, .mk (.call (.mk (.structGet ia m) finfo _) [ib]) _ _, k =>
    .mk (.call (.mk (.structGet (a.typedAt ia k) m) (annot #[] finfo) {})
        [b.typedAt ib (k + a.cellCount)])
      (annot #[a.cell k] finfo) {}
  | .call _ a b, .mk (.call (.mk (.get f) cinfo chints) [ia, ib]) info hints, k =>
    .mk (.call (.mk (.get f) (annot #[] cinfo) chints)
        [a.typedAt ia k, b.typedAt ib (k + a.cellCount)])
      (annot #[k + a.cellCount + b.cellCount] info) hints
  | _, _, _ => .mk .nop (annot #[] Loc.dummy) {}

/-- The elaboration half of `KFnLowers`: production elaboration of function `i`'s located field. -/
def KFnElabs (cfg : Config) (E : ModuleEnv) (i : Nat) (f : KFn) (name : String) (L : KFnLocs)
    (typed : List TypedInstr) (store : Store) : Prop :=
  match (kfnAt i f name L).desc with
  | .func _ _ (some s) (label, body) _ =>
    Elab.run { E with globals := [] }
      (elabFuncWith cfg (s.params.map (·.desc)) s.results body L.field label) = .ok (typed, store)
  | _ => False

end Silmaril.Wasm.Wax.Full.Decompile.Param
