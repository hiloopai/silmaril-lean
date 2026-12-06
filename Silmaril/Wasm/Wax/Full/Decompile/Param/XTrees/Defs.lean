module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Bodies.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IntUn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Cvt.Defs

@[expose] public section

/-! # Modules whose trees combine direct calls with `local.tee` and `local.set`

An `XTree` has the nodes of `TTree` (`TTrees.Defs`, which is unchanged) plus:
* a **direct call** `call j args` to function `j` of the module, whose operands are `XTree`s
  and may themselves write locals;
* an **integer unary operator** `iun t o a` (`IntUn.Defs`). Its type needs the Wasm guard
  `o.valid t`, and it converts by production's hazard cut to `iunopWax`;
* a **numeric conversion** `cvt c a` (`Cvt.Defs`). It needs `a` to have type `c.source`, and
  then has type `c.target`, so it changes the type. It converts by production's hazard cut to
  `cvtWax`, which reuses production's `Convert.convert` table.

A function (`XFnL`) has a signature, declared numeric locals, write statements `(k, e)` before its
value (`local.set k` of a tree), and a value tree.

Conversion and writes:
* `XTree.pw` is production's conversion, by the same cut as `ETree.pw` and `TTree.pw`. A call
  takes the general cut over its operands (`cutPre`/`cutOps` with no folding hazard);
* `XTree.ws` lists the written locals in operand order. A call records its operands' writes in
  order. A block or `if` body's writes are not recorded outward.

Typing (`XTree.ty?`) takes the locals `ps` and the module's signatures `sigs`. A call needs
`sigs[j]` to exist with parameters exactly its operands' types, and has that signature's result.

The module is `bfnMod` of the functions as `BFn`s (`XFnL.toB`), the shared `Bodies` shape.

**Scope.** These are structural claims about production validation, the typed fold and
conversion. There is no semantic preservation and no text or byte round trip. Writes go only to
locals that are already initialized. Calls are direct calls to single-result numeric signatures
of the same module. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Expression trees with `local.tee` and direct calls. -/
inductive XTree where
  | local (k : Nat)
  | int (t : Silmaril.Wasm.IntType) (b : BitVec t.width)
  | flt (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)
  | tee (k : Nat) (a : XTree)
  | bin (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) (a b : XTree)
  | fbin (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatBinOp) (a b : XTree)
  | icmp (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntRelOp) (a b : XTree)
  | fcmp (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatRelOp) (a b : XTree)
  | eqz (t : Silmaril.Wasm.IntType) (a : XTree)
  | funop (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatUnOp) (a : XTree)
  | sel (a b c : XTree)
  | block (t : Silmaril.Wasm.NumType) (body : XTree)
  | ite (t : Silmaril.Wasm.NumType) (c a b : XTree)
  | call (j : Nat) (args : List XTree)
  | iun (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntUnOp) (a : XTree)
  | cvt (c : Silmaril.Wasm.ConvertOp) (a : XTree)

mutual
/-- The instruction code of a tree. -/
def XTree.code : XTree → List Silmaril.Wasm.Instr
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
  | .call j args => XTree.codes args ++ [.call ⟨Convert.idx j⟩]
  | .iun t o a => a.code ++ [.intUnOp t o]
  | .cvt c a => a.code ++ [.convert c]

/-- The code of a list of trees, in order. -/
def XTree.codes : List XTree → List Silmaril.Wasm.Instr
  | [] => []
  | a :: as => a.code ++ XTree.codes as
end

mutual
/-- The fold tree of a tree. -/
def XTree.term : XTree → Fold.Term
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
  | .call j args => .node (Fold.head (.call ⟨Convert.idx j⟩)) 0 (XTree.terms args) []
  | .iun t o a => .node (Fold.head (.intUnOp t o)) 0 [a.term] []
  | .cvt c a => .node (Fold.head (.convert c)) 0 [a.term] []

/-- The fold trees of a list of trees. -/
def XTree.terms : List XTree → List Fold.Term
  | [] => []
  | a :: as => a.term :: XTree.terms as
end

mutual
/-- Production's conversion of a tree: its statement prefix and its expression. -/
def XTree.pw : XTree → List (Instr Loc) × Instr Loc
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
  | .call j args =>
    (cutPre false (XTree.cs args),
      Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j))))
        (cutOps false (XTree.cs args))))
  | .iun _ o a => (unPre a.pw.1 a.pw.2, iunopWax o (unArg a.pw.2))
  | .cvt c a => (unPre a.pw.1 a.pw.2, cvtWax c (unArg a.pw.2))

/-- The converted operands of a list of trees: each prefix and expression, with no label uses. -/
def XTree.cs : List XTree → List Convert.Conv
  | [] => []
  | a :: as => (a.pw.1, a.pw.2, []) :: XTree.cs as
end

mutual
/-- The locals a tree writes, in operand order, as production validation records them. A block
or `if` body's writes are not recorded outward. -/
def XTree.ws : XTree → List Nat
  | .local _ | .int _ _ | .flt _ _ => []
  | .tee k a => a.ws ++ [k]
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => a.ws ++ b.ws
  | .eqz _ a | .funop _ _ a => a.ws
  | .sel a b c => a.ws ++ b.ws ++ c.ws
  | .block _ _ => []
  | .ite _ c _ _ => c.ws
  | .call _ args => XTree.wss args
  | .iun _ _ a => a.ws
  | .cvt _ a => a.ws

/-- The locals a list of trees writes, in order. -/
def XTree.wss : List XTree → List Nat
  | [] => []
  | a :: as => a.ws ++ XTree.wss as
end

mutual
/-- The type of a tree over locals `ps` and module signatures `sigs`, if it is well typed. A `tee k a` needs local `k` to
exist with `a`'s type. A call needs its signature's parameters to be its operands' types. -/
def XTree.ty? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) :
    XTree → Option Silmaril.Wasm.NumType
  | .local k => ps[k]?
  | .int t _ => some (.int t)
  | .flt t _ => some (.float t)
  | .tee k a =>
    match ps[k]? with
    | some t => if a.ty? ps sigs = some t then some t else none
    | none => none
  | .bin t _ a b =>
    if a.ty? ps sigs = some (.int t) ∧ b.ty? ps sigs = some (.int t) then some (.int t) else none
  | .fbin t _ a b =>
    if a.ty? ps sigs = some (.float t) ∧ b.ty? ps sigs = some (.float t) then some (.float t) else none
  | .icmp t _ a b =>
    if a.ty? ps sigs = some (.int t) ∧ b.ty? ps sigs = some (.int t) then some (.int .i32) else none
  | .fcmp t _ a b =>
    if a.ty? ps sigs = some (.float t) ∧ b.ty? ps sigs = some (.float t) then some (.int .i32) else none
  | .eqz t a => if a.ty? ps sigs = some (.int t) then some (.int .i32) else none
  | .funop t _ a => if a.ty? ps sigs = some (.float t) then some (.float t) else none
  | .sel a b c =>
    match a.ty? ps sigs with
    | some nt => if b.ty? ps sigs = some nt ∧ c.ty? ps sigs = some (.int .i32) then some nt else none
    | none => none
  | .block t e => if e.ty? ps sigs = some t then some t else none
  | .ite t c a b =>
    if c.ty? ps sigs = some (.int .i32) ∧ a.ty? ps sigs = some t ∧ b.ty? ps sigs = some t then some t else none
  | .call j args =>
    match sigs[j]? with
    | some s => if XTree.tys? ps sigs args = some s.1 then some s.2 else none
    | none => none
  | .iun t o a => if o.valid t = true ∧ a.ty? ps sigs = some (.int t) then some (.int t) else none
  | .cvt c a => if a.ty? ps sigs = some c.source then some c.target else none

/-- The types of a list of trees, if all are well typed. -/
def XTree.tys? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) :
    List XTree → Option (List Silmaril.Wasm.NumType)
  | [] => some []
  | a :: as =>
    match a.ty? ps sigs, XTree.tys? ps sigs as with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

/-- The statements of a tree as a whole body: its prefix, then its expression. -/
def XTree.stmts (e : XTree) : List (Instr Loc) := e.pw.1 ++ [e.pw.2]

/-! ## Functions -/

/-- A function: its signature, its declared numeric locals, its write statements `(k, e)` in
order, and its value. -/
structure XFnL where
  sig : NumSig
  locals : List Silmaril.Wasm.NumType
  sets : List (Nat × XTree)
  body : XTree

/-- The code of one write statement `(k, e)`: the tree, then `local.set k`. -/
def xsetCode (w : Nat × XTree) : List Silmaril.Wasm.Instr :=
  w.2.code ++ [.localSet ⟨Convert.idx w.1⟩]

/-- The fold tree of one write statement. -/
def xsetTerm (w : Nat × XTree) : Fold.Term :=
  .node (Fold.head (.localSet ⟨Convert.idx w.1⟩)) 0 [w.2.term] []

/-- The statements of one write statement `(k, e)`: the tree's prefix, then `x_k = w`. -/
def xsetStmts (w : Nat × XTree) : List (Instr Loc) := w.2.pw.1 ++ [setWax w.1 w.2.pw.2]

/-- A function as a `BFn`: the code of every write statement then the value, the forest of one
tree per write statement then the value, and the statements of each in order. -/
def XFnL.toB (f : XFnL) : BFn :=
  ⟨f.sig, f.locals, f.sets.flatMap xsetCode ++ f.body.code,
    f.sets.map xsetTerm ++ [f.body.term], f.sets.flatMap xsetStmts ++ f.body.stmts⟩

/-- The signatures of the functions, in order. -/
def xfnSigsL (fs : List (String × XFnL)) : List NumSig := fs.map fun p => p.2.sig

/-- Every function has fewer than `2 ^ 32` parameters and declared locals together. -/
def xlocalsBoundedL (fs : List (String × XFnL)) : Prop :=
  ∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32

instance (fs : List (String × XFnL)) : Decidable (xlocalsBoundedL fs) :=
  inferInstanceAs (Decidable (∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32))

/-- A write statement `(k, e)` is well typed when local `k` exists, by the partition
`localTy?`, and `e` has its type. -/
def xsetOk (ps ls : List Silmaril.Wasm.NumType) (sigs : List NumSig) (w : Nat × XTree) : Bool :=
  match localTy? ps ls w.1 with
  | some t => w.2.ty? (ps ++ ls) sigs == some t
  | none => false

/-- Every write statement is well typed and every value has its function's result type. -/
def xtypesOkL (fs : List (String × XFnL)) : Bool :=
  fs.all fun p =>
    p.2.sets.all (xsetOk p.2.sig.1 p.2.locals (xfnSigsL fs)) &&
      p.2.body.ty? (p.2.sig.1 ++ p.2.locals) (xfnSigsL fs) == some p.2.sig.2

/-- The module of the functions. -/
def xtreesModL (fs : List (String × XFnL)) : Silmaril.Wasm.Module :=
  bfnMod (fs.map fun p => (p.1, p.2.toB))

/-- The expected AST of `xtreesModL fs`. -/
def xtreesAstL (fs : List (String × XFnL)) : Module Loc :=
  bfnAst (fs.map fun p => (p.1, p.2.toB))

end Silmaril.Wasm.Wax.Full.Decompile.Param
