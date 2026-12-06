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
comparisons, and `unPre`/`unArg` at float unary operators. On those supported paths, hoisting
cascades at any depth exactly as production does. As an admissibility restriction of the profile
(not a Wasm typing rule), operands of `eqz`, `select`, calls, blocks and `if` must have empty
prefixes; `ty?` checks this. `ETree.stmts e = e.pw.1 ++ [e.pw.2]` is the body's
statement list. Functions declare no locals.

`ETree.ty? ps sigs e` is the decidable type of `e` in a function with parameter types `ps`, when
the functions have signatures `sigs`. A call needs function `j` to exist, with parameters exactly
the operands' types; its type is `j`'s result. `typesOk fs` says every body has its function's
result type. There is no acyclicity condition.

`etreesMod fs` has one type per function, in function order (`sigRec`, duplicates allowed).
Function `i` has type index `i`, no locals, and its body's code, and is exported as `fs[i].1`.
`etreesAst fs` is the expected Wax AST:

* the type fields `t_i`, with unnamed parameters;
* then the function fields `f_i : t_i(x_0: T₀, …) -> R`, with body `e.wax` and the export
  attribute. A call is `f_j(w₁, …, wₙ)`. -/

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
/-- The Wax expression of a tree, as the decompiler writes it. -/
def ETree.wax : ETree → Instr Loc
  | .local k => Convert.mk (.get (Convert.ident (Convert.localName k)))
  | .int t b => litWax t b
  | .flt t b => floatWax t b
  | .fbin _ o a b => fbinWax o a.wax b.wax
  | .fcmp _ o a b => fcmpWax o a.wax b.wax
  | .icmp _ o a b => icmpWax o a.wax b.wax
  | .eqz _ a => eqzWax a.wax
  | .sel a b c => selectWax c.wax a.wax b.wax
  | .funop _ o a => funopWax o a.wax
  | .hoist _ o a => funopWax o a.wax
  | .bin _ o a b => binBody o a.wax b.wax
  | .call j args =>
    Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j)))) (ETree.waxes args))
  | .block t e => Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L [e.wax]))
  | .ite t c a b =>
    Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ c.wax (Convert.L [a.wax])
      (some (Convert.L [b.wax])))

/-- The Wax expressions of a list of trees. -/
def ETree.waxes : List ETree → List (Instr Loc)
  | [] => []
  | a :: as => a.wax :: ETree.waxes as
end

mutual
/-- The statement prefix and expression of a tree, as production conversion computes them:
the operands' prefixes are combined by production's cut (`binPre`/`binArg` for two operands,
`unPre`/`unArg` under the float unary folding hazard). Nodes whose operands are admissible only
with empty prefixes (`eqz`, `select`, calls, blocks, `if`) have an empty prefix. -/
def ETree.pw : ETree → List (Instr Loc) × Instr Loc
  | .local k => ([], Convert.mk (.get (Convert.ident (Convert.localName k))))
  | .int t b => ([], litWax t b)
  | .flt t b => ([], floatWax t b)
  | .fbin _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, fbinWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .fcmp _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, fcmpWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .icmp _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, icmpWax o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .eqz _ a => ([], eqzWax a.pw.2)
  | .sel a b c => ([], selectWax c.pw.2 a.pw.2 b.pw.2)
  | .funop _ o a => (unPre a.pw.1 a.pw.2, funopWax o (unArg a.pw.2))
  | .hoist _ o a => (unPre a.pw.1 a.pw.2, funopWax o (unArg a.pw.2))
  | .bin _ o a b => (binPre a.pw.1 a.pw.2 b.pw.1, binBody o (binArg a.pw.2 b.pw.1) b.pw.2)
  | .call j args =>
    ([], Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j)))) (ETree.ws args)))
  | .block t e => ([], Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L [e.pw.2])))
  | .ite t c a b =>
    ([], Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ c.pw.2 (Convert.L [a.pw.2])
      (some (Convert.L [b.pw.2]))))

/-- The expressions of a list of trees. -/
def ETree.ws : List ETree → List (Instr Loc)
  | [] => []
  | a :: as => a.pw.2 :: ETree.ws as
end

mutual
/-- The type of a tree, if it is well typed and admissible. Admissibility, a restriction of this
profile rather than of Wasm typing: operands of `eqz`, `select`, calls, blocks and `if` have
empty prefixes (`pw.1`). -/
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
  | .eqz t a =>
    if a.ty? ps sigs = some (.int t) ∧ a.pw.1.isEmpty = true then some (.int .i32) else none
  | .sel a b c =>
    match a.ty? ps sigs with
    | some nt =>
      if b.ty? ps sigs = some nt ∧ c.ty? ps sigs = some (.int .i32) ∧ a.pw.1.isEmpty = true ∧
          b.pw.1.isEmpty = true ∧ c.pw.1.isEmpty = true then some nt else none
    | none => none
  | .funop t _ a => if a.ty? ps sigs = some (.float t) then some (.float t) else none
  | .hoist t _ a => if a.ty? ps sigs = some (.float t) then some (.float t) else none
  | .bin t _ a b =>
    if a.ty? ps sigs = some (.int t) ∧ b.ty? ps sigs = some (.int t) then some (.int t) else none
  | .call j args =>
    match sigs[j]? with
    | some s => if ETree.tys? ps sigs args = some s.1 then some s.2 else none
    | none => none
  | .block t e => if e.ty? ps sigs = some t ∧ e.pw.1.isEmpty = true then some t else none
  | .ite t c a b =>
    if c.ty? ps sigs = some (.int .i32) ∧ a.ty? ps sigs = some t ∧ b.ty? ps sigs = some t ∧
        c.pw.1.isEmpty = true ∧ a.pw.1.isEmpty = true ∧ b.pw.1.isEmpty = true then
      some t
    else none

/-- The types of a list of trees, if all are well typed with empty prefixes. -/
def ETree.tys? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) :
    List ETree → Option (List Silmaril.Wasm.NumType)
  | [] => some []
  | a :: as =>
    match a.ty? ps sigs, ETree.tys? ps sigs as with
    | some t, some ts => if a.pw.1.isEmpty then some (t :: ts) else none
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

/-- A function of the profile: its signature and its body. -/
abbrev EFn := NumSig × ETree

/-- The signatures of the functions, in order. -/
def efnSigs (fs : List (String × EFn)) : List NumSig := fs.map fun p => p.2.1

/-- Every signature has fewer than `2 ^ 32` parameters, so every local index is exact. -/
def paramsBounded (fs : List (String × EFn)) : Prop := ∀ p ∈ fs, p.2.1.1.length < 2 ^ 32

instance (fs : List (String × EFn)) : Decidable (paramsBounded fs) :=
  inferInstanceAs (Decidable (∀ p ∈ fs, p.2.1.1.length < 2 ^ 32))

/-- Every body has its function's result type as a whole body (`bodyTy?`). -/
def typesOk (fs : List (String × EFn)) : Bool :=
  fs.all fun p => p.2.2.bodyTy? p.2.1.1 (efnSigs fs) == some p.2.1.2

/-- The module: one type per function, then the functions (function `i` of type `i`), exported
in order. -/
def etreesMod (fs : List (String × EFn)) : Silmaril.Wasm.Module :=
  { types := fs.map fun p => sigRec p.2.1
    funcs := fs.zipIdx.map fun (p, i) => Silmaril.Wasm.Func.mk ⟨Convert.idx i⟩ [] p.2.2.code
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

/-- The expected field of function `i` with signature `s` and body `e`, exported as `name`. -/
def etreeFnField (i : Nat) (f : EFn) (name : String) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName i)) (some (Convert.ident (Convert.typeName i)))
    (some (sigFuncType f.1)) (none, f.2.stmts) [Convert.stringAttr "export" name])

/-- The expected AST of `etreesMod fs`. -/
def etreesAst (fs : List (String × EFn)) : Module Loc :=
  fs.zipIdx.map (fun (p, i) => sigTypeField i p.2.1) ++
    fs.zipIdx.map fun (p, i) => etreeFnField i p.2 p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param
