module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Bodies.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs

@[expose] public section

/-! # Modules whose trees write locals inside expressions (`local.tee`)

A `TTree` is an expression tree over a function's locals, with nodes for:
* locals and integer and float constants;
* integer and float binary operators, integer and float comparisons, `eqz`;
* float unary operators (production's folding hazard);
* the untyped numeric `select`;
* value-typed `block` and `if`;
* **`local.tee k a`**, which writes local `k` and keeps its value.

A function (`TFnL`) has a signature, declared numeric locals, write statements `(k, e)` before
its value (`local.set k` of a tree), and a value tree.

`TTree.pw` is production's conversion, computed by the same cut as `ETree.pw`:
* `tee k a` keeps `a`'s prefix and gives `teeWax k w`. A `tee` is not `Convert.foldable`, so it is
  never hoisted;
* `TTree.ws` lists the locals each tree writes, in operand order, as production validation
  records them. A block or `if` body's writes are not recorded outward (production checks them
  with `localsOk`), so a block contributes `[]` and an `if` only its condition's writes.

The module is `bfnMod` of the functions as `BFn`s (`TFnL.toB`).

**Scope.** These are structural claims about production validation, the typed fold and
conversion. There is no semantic preservation and no text or byte round trip. Writes go only to
locals that are already initialized: every parameter and declared numeric local. There are no
calls in `TTree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Expression trees with `local.tee`. -/
inductive TTree where
  | local (k : Nat)
  | int (t : Silmaril.Wasm.IntType) (b : BitVec t.width)
  | flt (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)
  | tee (k : Nat) (a : TTree)
  | bin (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) (a b : TTree)
  | fbin (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatBinOp) (a b : TTree)
  | icmp (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntRelOp) (a b : TTree)
  | fcmp (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatRelOp) (a b : TTree)
  | eqz (t : Silmaril.Wasm.IntType) (a : TTree)
  | funop (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatUnOp) (a : TTree)
  | sel (a b c : TTree)
  | block (t : Silmaril.Wasm.NumType) (body : TTree)
  | ite (t : Silmaril.Wasm.NumType) (c a b : TTree)

/-- The instruction code of a tree. -/
def TTree.code : TTree → List Silmaril.Wasm.Instr
  | .local k => [.localGet ⟨Convert.idx k⟩]
  | .int t b => [.intConst t b]
  | .flt t b => [.floatConst t b]
  | .tee k a => a.code ++ [.localTee ⟨Convert.idx k⟩]
  | .bin t o a b => a.code ++ b.code ++ [.intBinOp t o]
  | .fbin t o a b => a.code ++ b.code ++ [.floatBinOp t o]
  | .icmp t o a b => a.code ++ b.code ++ [.intRelOp t o]
  | .fcmp t o a b => a.code ++ b.code ++ [.floatRelOp t o]
  | .eqz t a => a.code ++ [.intTestOp t .eqz]
  | .funop t o a => a.code ++ [.floatUnOp t o]
  | .sel a b c => a.code ++ b.code ++ c.code ++ [.select none]
  | .block t e => [.block (.value (.num t)) e.code]
  | .ite t c a b => c.code ++ [.if_ (.value (.num t)) a.code b.code]

/-- The fold tree of a tree. -/
def TTree.term : TTree → Fold.Term
  | .local k => .node (Fold.head (.localGet ⟨Convert.idx k⟩)) 0 [] []
  | .int t b => .node (Fold.head (.intConst t b)) 0 [] []
  | .flt t b => .node (Fold.head (.floatConst t b)) 0 [] []
  | .tee k a => .node (Fold.head (.localTee ⟨Convert.idx k⟩)) 0 [a.term] []
  | .bin t o a b => .node (Fold.head (.intBinOp t o)) 0 [a.term, b.term] []
  | .fbin t o a b => .node (Fold.head (.floatBinOp t o)) 0 [a.term, b.term] []
  | .icmp t o a b => .node (Fold.head (.intRelOp t o)) 0 [a.term, b.term] []
  | .fcmp t o a b => .node (Fold.head (.floatRelOp t o)) 0 [a.term, b.term] []
  | .eqz t a => .node (Fold.head (.intTestOp t .eqz)) 0 [a.term] []
  | .funop t o a => .node (Fold.head (.floatUnOp t o)) 0 [a.term] []
  | .sel a b c => .node (Fold.head (.select none)) 0 [a.term, b.term, c.term] []
  | .block t e => .node (Fold.head (.block (.value (.num t)) e.code)) 0 [] [[e.term]]
  | .ite t c a b =>
    .node (Fold.head (.if_ (.value (.num t)) a.code b.code)) 0 [c.term] [[a.term], [b.term]]

/-- Production's conversion of a tree: its statement prefix and its expression. -/
def TTree.pw : TTree → List (Instr Loc) × Instr Loc
  | .local k => ([], Convert.mk (.get (Convert.ident (Convert.localName k))))
  | .int t b => ([], litWax t b)
  | .flt t b => ([], floatWax t b)
  | .tee k a => (a.pw.1, teeWax k a.pw.2)
  | .bin _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, binBody o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .fbin _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, fbinWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .icmp _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, icmpWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .fcmp _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, fcmpWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .eqz _ a => (a.pw.1, eqzWax a.pw.2)
  | .funop _ o a => (unPre a.pw.1 a.pw.2, funopWax o (unArg a.pw.2))
  | .sel a b c =>
    (cutPre false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])],
      selectWax
        ((cutOps false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])]).getD 2
          Convert.hole)
        ((cutOps false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])]).getD 0
          Convert.hole)
        ((cutOps false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])]).getD 1
          Convert.hole))
  | .block t e =>
    ([], Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L (e.pw.1 ++ [e.pw.2]))))
  | .ite t c a b =>
    (c.pw.1, Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ c.pw.2
      (Convert.L (a.pw.1 ++ [a.pw.2])) (some (Convert.L (b.pw.1 ++ [b.pw.2])))))

/-- The locals a tree writes, in operand order, as production validation records them. A block
or `if` body's writes are not recorded outward. -/
def TTree.ws : TTree → List Nat
  | .local _ | .int _ _ | .flt _ _ => []
  | .tee k a => a.ws ++ [k]
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => a.ws ++ b.ws
  | .eqz _ a | .funop _ _ a => a.ws
  | .sel a b c => a.ws ++ b.ws ++ c.ws
  | .block _ _ => []
  | .ite _ c _ _ => c.ws

/-- The type of a tree over locals `ps`, if it is well typed. A `tee k a` needs local `k` to
exist with `a`'s type. -/
def TTree.ty? (ps : List Silmaril.Wasm.NumType) : TTree → Option Silmaril.Wasm.NumType
  | .local k => ps[k]?
  | .int t _ => some (.int t)
  | .flt t _ => some (.float t)
  | .tee k a =>
    match ps[k]? with
    | some t => if a.ty? ps = some t then some t else none
    | none => none
  | .bin t _ a b =>
    if a.ty? ps = some (.int t) ∧ b.ty? ps = some (.int t) then some (.int t) else none
  | .fbin t _ a b =>
    if a.ty? ps = some (.float t) ∧ b.ty? ps = some (.float t) then some (.float t) else none
  | .icmp t _ a b =>
    if a.ty? ps = some (.int t) ∧ b.ty? ps = some (.int t) then some (.int .i32) else none
  | .fcmp t _ a b =>
    if a.ty? ps = some (.float t) ∧ b.ty? ps = some (.float t) then some (.int .i32) else none
  | .eqz t a => if a.ty? ps = some (.int t) then some (.int .i32) else none
  | .funop t _ a => if a.ty? ps = some (.float t) then some (.float t) else none
  | .sel a b c =>
    match a.ty? ps with
    | some nt => if b.ty? ps = some nt ∧ c.ty? ps = some (.int .i32) then some nt else none
    | none => none
  | .block t e => if e.ty? ps = some t then some t else none
  | .ite t c a b =>
    if c.ty? ps = some (.int .i32) ∧ a.ty? ps = some t ∧ b.ty? ps = some t then some t else none

/-- The statements of a tree as a whole body: its prefix, then its expression. -/
def TTree.stmts (e : TTree) : List (Instr Loc) := e.pw.1 ++ [e.pw.2]

/-! ## Functions -/

/-- A function: its signature, its declared numeric locals, its write statements `(k, e)` in
order, and its value. -/
structure TFnL where
  sig : NumSig
  locals : List Silmaril.Wasm.NumType
  sets : List (Nat × TTree)
  body : TTree

/-- The code of one write statement `(k, e)`: the tree, then `local.set k`. -/
def tsetCode (w : Nat × TTree) : List Silmaril.Wasm.Instr :=
  w.2.code ++ [.localSet ⟨Convert.idx w.1⟩]

/-- The fold tree of one write statement. -/
def tsetTerm (w : Nat × TTree) : Fold.Term :=
  .node (Fold.head (.localSet ⟨Convert.idx w.1⟩)) 0 [w.2.term] []

/-- The statements of one write statement `(k, e)`: the tree's prefix, then `x_k = w`. -/
def tsetStmts (w : Nat × TTree) : List (Instr Loc) := w.2.pw.1 ++ [setWax w.1 w.2.pw.2]

/-- A function as a `BFn`: the code of every write statement then the value, the forest of one
tree per write statement then the value, and the statements of each in order. -/
def TFnL.toB (f : TFnL) : BFn :=
  ⟨f.sig, f.locals, f.sets.flatMap tsetCode ++ f.body.code,
    f.sets.map tsetTerm ++ [f.body.term], f.sets.flatMap tsetStmts ++ f.body.stmts⟩

/-- Every function has fewer than `2 ^ 32` parameters and declared locals together. -/
def tlocalsBoundedL (fs : List (String × TFnL)) : Prop :=
  ∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32

instance (fs : List (String × TFnL)) : Decidable (tlocalsBoundedL fs) :=
  inferInstanceAs (Decidable (∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32))

/-- A write statement `(k, e)` is well typed when local `k` exists, by the partition
`localTy?`, and `e` has its type. -/
def tsetOk (ps ls : List Silmaril.Wasm.NumType) (w : Nat × TTree) : Bool :=
  match localTy? ps ls w.1 with
  | some t => w.2.ty? (ps ++ ls) == some t
  | none => false

/-- Every write statement is well typed and every value has its function's result type. -/
def ttypesOkL (fs : List (String × TFnL)) : Bool :=
  fs.all fun p =>
    p.2.sets.all (tsetOk p.2.sig.1 p.2.locals) &&
      p.2.body.ty? (p.2.sig.1 ++ p.2.locals) == some p.2.sig.2

/-- The module of the functions. -/
def ttreesModL (fs : List (String × TFnL)) : Silmaril.Wasm.Module :=
  bfnMod (fs.map fun p => (p.1, p.2.toB))

/-- The expected AST of `ttreesModL fs`. -/
def ttreesAstL (fs : List (String × TFnL)) : Module Loc :=
  bfnAst (fs.map fun p => (p.1, p.2.toB))

end Silmaril.Wasm.Wax.Full.Decompile.Param
