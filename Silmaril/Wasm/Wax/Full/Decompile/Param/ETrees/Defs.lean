module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IntOps.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Fold.Defs

@[expose] public section

/-! # A parametric profile: functions with their own numeric signatures and direct calls

Each function has its own single-result numeric signature (`NumSig`) and a body `ETree`:

* `local k`: local `k`, which must be a parameter;
* `int t b`: the integer constant `b` of type `t`;
* `flt t b`: the float constant `b` of type `t`, decompiled as `floatWax t b`;
* `fbin t o a b`: a float binary operator at type `t`, decompiled as `fbinWax o a b`;
* `fcmp t o a b`: a float comparison at type `t`, with an `i32` result, decompiled as
  `fcmpWax o a b`;
* `icmp t o a b`: an integer comparison at type `t`, with an `i32` result (`icmpWax`);
* `eqz t a`: `eqz` at type `t`, with an `i32` result (`eqzWax`);
* `funop t o a`: a float unary operator at type `t`, on any operand. Production treats it as a
  folding hazard: an operand that is `Convert.foldable` (a literal, unary operator or cast) is
  hoisted to a statement. `pw` computes this with `unPre`/`unArg`;
* `hoist t o a`: the same as `funop`. It is kept from the earlier root-only form;
* `sel a b c`: the untyped `select` of `a` and `b` of the same numeric type on the `i32`
  condition `c`, decompiled `c ? a : b` (`selectWax`);
* `bin t o a b`: an integer binary operator at type `t`;
* `call j args`: a direct call of function `j` on the operands `args`, of any numeric types;
* `block t e`: a value-typed block `block (result t) e end`, decompiled `do T { e }`;
* `ite t c a b`: a value-typed `if`, `c; if (result t) a else b end`, decompiled
  `if c => T { a } else { b }`, with an `i32` condition.

Blocks and `if`s never branch to their labels, so every tree is an inline operand.

Floats appear as constants, binary-operator results, comparison operands, parameters, results,
call operands and block results, and under unary operators with non-foldable operands. There
are no conversions.

`ETree.pw e` is the statement prefix and expression that production conversion gives `e`.
Operand prefixes are combined by production's cut: `binPre`/`binArg` at binary operators and
comparisons, `unPre`/`unArg` at float unary operators, unchanged through `eqz`, and by the
general cut (`cutPre`/`cutOps`) over the operands of `select` and calls. A block or `if` branch
keeps its body's prefix inside the body, and an `if`'s condition passes its prefix up. So
hoisting cascades through every node of the profile exactly as production does.
`ETree.stmts e = e.pw.1 ++ [e.pw.2]` is the body's statement list. Functions may declare
numeric locals (`EFnL`); a function field is their declarations (`declsOf`) followed by
`ETree.stmts`.

`ETree.ty? ps sigs e` is the decidable type of `e` in a function with parameter types `ps`, when
the functions have signatures `sigs`. A call needs function `j` to exist, with parameters exactly
the operands' types; its type is `j`'s result. `typesOk fs` says every body has its function's
result type. There is no acyclicity condition.

`etreesMod fs` has one type per function, in function order (`sigRec`, duplicates allowed).
Function `i` has type index `i`, its declared locals, and its body's code, and is exported as
`fs[i].1`. (`etreesMod`, without declared locals, is `etreesModL` on `embedL`.)
`etreesAst fs` is the expected Wax AST:

* the type fields `t_i`, with unnamed parameters;
* then the function fields `f_i : t_i(x_0: T₀, …) -> R`, with body statements `e.stmts` and
  the export attribute. A call is `f_j(w₁, …, wₙ)`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A function body over numeric locals, integer constants and operators, and direct calls. -/
inductive ETree where
  | local (k : Nat)
  | int (t : Silmaril.Wasm.IntType) (b : BitVec t.width)
  | flt (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)
  | fbin (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatBinOp) (a b : ETree)
  | fcmp (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatRelOp) (a b : ETree)
  | icmp (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntRelOp) (a b : ETree)
  | eqz (t : Silmaril.Wasm.IntType) (a : ETree)
  | sel (a b c : ETree)
  | funop (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatUnOp) (a : ETree)
  | hoist (t : Silmaril.Wasm.FloatType) (o : Silmaril.Wasm.FloatUnOp) (a : ETree)
  | bin (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) (a b : ETree)
  | call (j : Nat) (args : List ETree)
  | block (t : Silmaril.Wasm.NumType) (body : ETree)
  | ite (t : Silmaril.Wasm.NumType) (c a b : ETree)

mutual
/-- The post-order stack code of a tree. -/
def ETree.code : ETree → List Silmaril.Wasm.Instr
  | .local k => [.localGet ⟨Convert.idx k⟩]
  | .int t b => [.intConst t b]
  | .flt t b => [.floatConst t b]
  | .fbin t o a b => a.code ++ b.code ++ [.floatBinOp t o]
  | .fcmp t o a b => a.code ++ b.code ++ [.floatRelOp t o]
  | .icmp t o a b => a.code ++ b.code ++ [.intRelOp t o]
  | .eqz t a => a.code ++ [.intTestOp t .eqz]
  | .sel a b c => a.code ++ b.code ++ c.code ++ [.select none]
  | .funop t o a => a.code ++ [.floatUnOp t o]
  | .hoist t o a => a.code ++ [.floatUnOp t o]
  | .bin t o a b => a.code ++ b.code ++ [.intBinOp t o]
  | .call j args => ETree.codes args ++ [.call ⟨Convert.idx j⟩]
  | .block t e => [.block (.value (.num t)) e.code]
  | .ite t c a b => c.code ++ [.if_ (.value (.num t)) a.code b.code]

/-- The code of a list of trees, in order. -/
def ETree.codes : List ETree → List Silmaril.Wasm.Instr
  | [] => []
  | a :: as => a.code ++ ETree.codes as
end

mutual
/-- The statement prefix and expression of a tree, as production conversion computes them:
the operands' prefixes are combined by production's cut (`binPre`/`binArg` for two operands,
`unPre`/`unArg` under the float unary folding hazard, the general cut over `select` and call
operands); `eqz` passes its operand's prefix through, a block keeps its body's prefix inside, and
an `if` passes its condition's prefix up and keeps its branches' inside. -/
def ETree.pw : ETree → List (Instr Loc) × Instr Loc
  | .local k => ([], Convert.mk (.get (Convert.ident (Convert.localName k))))
  | .int t b => ([], litWax t b)
  | .flt t b => ([], floatWax t b)
  | .fbin _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, fbinWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .fcmp _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, fcmpWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .icmp _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, icmpWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .eqz _ a => (a.pw.1, eqzWax a.pw.2)
  | .sel a b c =>
    (cutPre false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])],
      selectWax
        ((cutOps false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])]).getD 2
          Convert.hole)
        ((cutOps false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])]).getD 0
          Convert.hole)
        ((cutOps false [(a.pw.1, a.pw.2, []), (b.pw.1, b.pw.2, []), (c.pw.1, c.pw.2, [])]).getD 1
          Convert.hole))
  | .funop _ o a => (unPre a.pw.1 a.pw.2, funopWax o (unArg a.pw.2))
  | .hoist _ o a => (unPre a.pw.1 a.pw.2, funopWax o (unArg a.pw.2))
  | .bin _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, binBody o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .call j args =>
    (cutPre false (ETree.cs args),
      Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j))))
        (cutOps false (ETree.cs args))))
  | .block t e =>
    ([], Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L (e.pw.1 ++ [e.pw.2]))))
  | .ite t c a b =>
    (c.pw.1, Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ c.pw.2
      (Convert.L (a.pw.1 ++ [a.pw.2])) (some (Convert.L (b.pw.1 ++ [b.pw.2])))))

/-- The converted operands of a list of trees: each prefix and expression, with no label uses. -/
def ETree.cs : List ETree → List Convert.Conv
  | [] => []
  | a :: as => (a.pw.1, a.pw.2, []) :: ETree.cs as
end

/-- The expression projection of a tree: `e.pw.2`, the expression that follows the statement
prefix `e.pw.1`. For a tree with an empty prefix this is the whole decompiled expression. For a
tree whose prefix is non-empty it contains holes, and the prefix is not part of it. It is
**not** a standalone rendering of the tree: a body's output is `e.stmts = e.pw.1 ++ [e.pw.2]`.
(This replaces an earlier separate traversal, which agreed with `pw.2` only on prefix-free
trees.) -/
abbrev ETree.wax (e : ETree) : Instr Loc := e.pw.2

mutual
/-- The type of a tree, if it is well typed. -/
def ETree.ty? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) :
    ETree → Option Silmaril.Wasm.NumType
  | .local k => ps[k]?
  | .int t _ => some (.int t)
  | .flt t _ => some (.float t)
  | .fbin t _ a b =>
    if a.ty? ps sigs = some (.float t) ∧ b.ty? ps sigs = some (.float t) then some (.float t)
    else none
  | .fcmp t _ a b =>
    if a.ty? ps sigs = some (.float t) ∧ b.ty? ps sigs = some (.float t) then some (.int .i32)
    else none
  | .icmp t _ a b =>
    if a.ty? ps sigs = some (.int t) ∧ b.ty? ps sigs = some (.int t) then some (.int .i32)
    else none
  | .eqz t a => if a.ty? ps sigs = some (.int t) then some (.int .i32) else none
  | .sel a b c =>
    match a.ty? ps sigs with
    | some nt =>
      if b.ty? ps sigs = some nt ∧ c.ty? ps sigs = some (.int .i32) then some nt else none
    | none => none
  | .funop t _ a => if a.ty? ps sigs = some (.float t) then some (.float t) else none
  | .hoist t _ a => if a.ty? ps sigs = some (.float t) then some (.float t) else none
  | .bin t _ a b =>
    if a.ty? ps sigs = some (.int t) ∧ b.ty? ps sigs = some (.int t) then some (.int t) else none
  | .call j args =>
    match sigs[j]? with
    | some s => if ETree.tys? ps sigs args = some s.1 then some s.2 else none
    | none => none
  | .block t e => if e.ty? ps sigs = some t then some t else none
  | .ite t c a b =>
    if c.ty? ps sigs = some (.int .i32) ∧ a.ty? ps sigs = some t ∧ b.ty? ps sigs = some t then
      some t
    else none

/-- The types of a list of trees, if all are well typed with empty prefixes. -/
def ETree.tys? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) :
    List ETree → Option (List Silmaril.Wasm.NumType)
  | [] => some []
  | a :: as =>
    match a.ty? ps sigs, ETree.tys? ps sigs as with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

mutual
/-- The fold tree of a tree. -/
def ETree.term : ETree → Fold.Term
  | .local k => .node (Fold.head (.localGet ⟨Convert.idx k⟩)) 0 [] []
  | .int t b => .node (Fold.head (.intConst t b)) 0 [] []
  | .flt t b => .node (Fold.head (.floatConst t b)) 0 [] []
  | .fbin t o a b => .node (Fold.head (.floatBinOp t o)) 0 [a.term, b.term] []
  | .fcmp t o a b => .node (Fold.head (.floatRelOp t o)) 0 [a.term, b.term] []
  | .icmp t o a b => .node (Fold.head (.intRelOp t o)) 0 [a.term, b.term] []
  | .eqz t a => .node (Fold.head (.intTestOp t .eqz)) 0 [a.term] []
  | .sel a b c => .node (Fold.head (.select none)) 0 [a.term, b.term, c.term] []
  | .funop t o a => .node (Fold.head (.floatUnOp t o)) 0 [a.term] []
  | .hoist t o a => .node (Fold.head (.floatUnOp t o)) 0 [a.term] []
  | .bin t o a b => .node (Fold.head (.intBinOp t o)) 0 [a.term, b.term] []
  | .call j args => .node (Fold.head (.call ⟨Convert.idx j⟩)) 0 (ETree.terms args) []
  | .block t e => .node (Fold.head (.block (.value (.num t)) e.code)) 0 [] [[e.term]]
  | .ite t c a b =>
    .node (Fold.head (.if_ (.value (.num t)) a.code b.code)) 0 [c.term] [[a.term], [b.term]]

/-- The fold trees of a list of trees. -/
def ETree.terms : List ETree → List Fold.Term
  | [] => []
  | a :: as => a.term :: ETree.terms as
end

/-- The type of a tree as a whole function body. This is `ty?`; it is kept as a name for the
module condition `typesOk`. -/
def ETree.bodyTy? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) (e : ETree) :
    Option Silmaril.Wasm.NumType :=
  e.ty? ps sigs

/-- The statements of a tree as a whole function body: its prefix, then its expression. -/
def ETree.stmts (e : ETree) : List (Instr Loc) := e.pw.1 ++ [e.pw.2]

/-! ## Functions with declared locals

A function of the profile has a signature, a list of declared numeric locals, and a body. Its
locals are indexed by production's **partition**: index `k < np` (with `np` the number of
parameters) is parameter `k`, and index `np + j` is declared local `j` (`localTy?`). Production
`funcField` writes the declarations first, one `let x_{np+j}: T;` per declared local in order
(`declsOf`), then the body's statements. -/

/-- A function: its signature, its declared numeric locals, and its body. -/
structure EFnL where
  sig : NumSig
  locals : List Silmaril.Wasm.NumType
  body : ETree

/-- The type of local `k` of a function with parameters `ps` and declared locals `ls`: parameter
`k` when `k < ps.length`, otherwise declared local `k - ps.length`. -/
def localTy? (ps ls : List Silmaril.Wasm.NumType) (k : Nat) : Option Silmaril.Wasm.NumType :=
  if k < ps.length then ps[k]? else ls[k - ps.length]?

/-- The declarations of the declared locals `ls` after `np` parameters, as production writes
them: `let x_{np+j}: T;` for the `j`-th declared local, in order. -/
def declsOf (np : Nat) (ls : List Silmaril.Wasm.NumType) : List (Instr Loc) :=
  ls.zipIdx.map fun (t, j) =>
    Convert.mk (.let_ [(some (Convert.ident (Convert.localName (np + j))),
      some (Convert.numType t))] none)

/-- The signatures of the functions, in order. -/
def efnSigsL (fs : List (String × EFnL)) : List NumSig := fs.map fun p => p.2.sig

/-- Every function has fewer than `2 ^ 32` parameters and declared locals together, so every
local index is exact. -/
def localsBoundedL (fs : List (String × EFnL)) : Prop :=
  ∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32

instance (fs : List (String × EFnL)) : Decidable (localsBoundedL fs) :=
  inferInstanceAs (Decidable (∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32))

/-- Every body has its function's result type, with its locals typed by the partition
(parameters, then declared locals). -/
def typesOkL (fs : List (String × EFnL)) : Bool :=
  fs.all fun p => p.2.body.bodyTy? (p.2.sig.1 ++ p.2.locals) (efnSigsL fs) == some p.2.sig.2

/-- The module: one type per function, then the functions (function `i` of type `i`, with its
declared locals), exported in order. -/
def etreesModL (fs : List (String × EFnL)) : Silmaril.Wasm.Module :=
  { types := fs.map fun p => sigRec p.2.sig
    funcs := fs.zipIdx.map fun (p, i) =>
      Silmaril.Wasm.Func.mk ⟨Convert.idx i⟩ (p.2.locals.map Silmaril.Wasm.ValType.num) p.2.body.code
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

/-- The expected type field `t_i` of signature `s`. -/
def sigTypeField (i : Nat) (s : NumSig) : Located (ModuleField Loc) :=
  Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName i),
    (⟨.func ⟨s.1.map fun nt => Convert.L (none, Convert.numType nt), [Convert.numType s.2]⟩,
      none, true, none, none⟩ : SubType))])

/-- The expected signature of a function with signature `s`: parameters named `x_k`. -/
def sigFuncType (s : NumSig) : FuncType :=
  ⟨(s.1.map Convert.numType).zipIdx.map fun (t, k) =>
    Convert.L (some (Convert.ident (Convert.localName k)), t), [Convert.numType s.2]⟩

/-- The expected field of function `i`, exported as `name`: the declarations of its declared
locals, then its body's statements. -/
def etreeFnFieldL (i : Nat) (f : EFnL) (name : String) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName i)) (some (Convert.ident (Convert.typeName i)))
    (some (sigFuncType f.sig)) (none, declsOf f.sig.1.length f.locals ++ f.body.stmts)
    [Convert.stringAttr "export" name])

/-- The expected AST of `etreesModL fs`. -/
def etreesAstL (fs : List (String × EFnL)) : Module Loc :=
  fs.zipIdx.map (fun (p, i) => sigTypeField i p.2.sig) ++
    fs.zipIdx.map fun (p, i) => etreeFnFieldL i p.2 p.1

/-! ## Functions without declared locals

The original profile, as the special case with no declared locals. -/

/-- A function of the profile without declared locals: its signature and its body. -/
abbrev EFn := NumSig × ETree

/-- A function without declared locals, as an `EFnL`. -/
def EFn.toL (f : EFn) : EFnL := ⟨f.1, [], f.2⟩

/-- The functions as `EFnL`s with no declared locals. -/
def embedL (fs : List (String × EFn)) : List (String × EFnL) := fs.map fun p => (p.1, p.2.toL)

/-- The signatures of the functions, in order. -/
def efnSigs (fs : List (String × EFn)) : List NumSig := fs.map fun p => p.2.1

/-- Every signature has fewer than `2 ^ 32` parameters, so every local index is exact. -/
def paramsBounded (fs : List (String × EFn)) : Prop := ∀ p ∈ fs, p.2.1.1.length < 2 ^ 32

instance (fs : List (String × EFn)) : Decidable (paramsBounded fs) :=
  inferInstanceAs (Decidable (∀ p ∈ fs, p.2.1.1.length < 2 ^ 32))

/-- Every body has its function's result type as a whole body (`bodyTy?`). -/
def typesOk (fs : List (String × EFn)) : Bool := typesOkL (embedL fs)

/-- The module: one type per function, then the functions (function `i` of type `i`), exported
in order. -/
def etreesMod (fs : List (String × EFn)) : Silmaril.Wasm.Module := etreesModL (embedL fs)

/-- The expected field of function `i` with signature `s` and body `e`, exported as `name`: the
case of `etreeFnFieldL` with no declared locals. -/
def etreeFnField (i : Nat) (f : EFn) (name : String) : Located (ModuleField Loc) :=
  etreeFnFieldL i f.toL name

/-- The expected AST of `etreesMod fs`. -/
def etreesAst (fs : List (String × EFn)) : Module Loc := etreesAstL (embedL fs)

end Silmaril.Wasm.Wax.Full.Decompile.Param
