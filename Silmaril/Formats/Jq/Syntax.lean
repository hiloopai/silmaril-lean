module

public import Silmaril.Formats.Jq.Defs
public meta import Silmaril.Formats.Jq.Defs
public meta import Lean

/-!
# Compile-time `jq` 1.8.1 query macros (`jq"..."` and `jq_cert"..."`)

Provides scoped compile-time query literals under `Silmaril.Formats.Jq.Syntax`
(`open scoped Silmaril.Formats.Jq.Syntax`):

- `jq"<filter>"`: parses `<filter>` at elaboration time using the production pure parser
  `Silmaril.Formats.Jq.compile`, reporting lex/syntax/unsupported errors at the literal site
  and emitting a pre-parsed `Expr` (or `Compiled` when expected type is `Compiled`).
- `jq_cert"<filter>"`: emits a `ParsedQuery` bundling the pre-parsed `Compiled` filter with a
  kernel-checked `rfl` certificate `parse compiled.source = .ok compiled.expr`, so callers
  do not need to trust the elaborator and can cache parse certificates once.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Formats.Jq

/-- A compiled `jq` query bundled with a kernel-checked parse certificate. -/
structure ParsedQuery where
  compiled : Compiled
  parse_eq : parse compiled.source = .ok compiled.expr

namespace Syntax

open Lean Elab Term Parser

private meta def quoteOption {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) : Option α → Lean.Expr
  | none => Lean.mkApp (Lean.mkConst ``Option.none [Lean.Level.zero]) ty
  | some a => Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) ty (f a)

private meta def quoteList {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) : List α → Lean.Expr
  | [] => Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) ty
  | a :: as => Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) ty (f a) (quoteList ty f as)

private meta def quoteNum (n : Num) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Num.mk) (Lean.toExpr n.mantissa) (Lean.toExpr n.exponent)

private meta def quoteLiteral : Literal → Lean.Expr
  | .null => Lean.mkConst ``Literal.null
  | .bool b => Lean.mkApp (Lean.mkConst ``Literal.bool) (Lean.toExpr b)
  | .number n => Lean.mkApp (Lean.mkConst ``Literal.number) (quoteNum n)
  | .string s => Lean.mkApp (Lean.mkConst ``Literal.string) (Lean.toExpr s)

private meta def quoteBinOp : BinOp → Lean.Expr
  | .or => Lean.mkConst ``BinOp.or
  | .and => Lean.mkConst ``BinOp.and
  | .eq => Lean.mkConst ``BinOp.eq
  | .neq => Lean.mkConst ``BinOp.neq
  | .lt => Lean.mkConst ``BinOp.lt
  | .le => Lean.mkConst ``BinOp.le
  | .gt => Lean.mkConst ``BinOp.gt
  | .ge => Lean.mkConst ``BinOp.ge
  | .add => Lean.mkConst ``BinOp.add
  | .sub => Lean.mkConst ``BinOp.sub
  | .mul => Lean.mkConst ``BinOp.mul
  | .div => Lean.mkConst ``BinOp.div
  | .mod => Lean.mkConst ``BinOp.mod

private meta def jqExprTy : Lean.Expr :=
  Lean.mkConst ``Silmaril.Formats.Jq.Expr

private meta def jqObjEntryTy : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``ObjEntry) jqExprTy

private meta def jqPatternTy : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``Pattern) jqExprTy

private meta def jqPatObjEntryTy : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``PatObjEntry) jqExprTy jqPatternTy

private meta def jqParamTy : Lean.Expr :=
  Lean.mkConst ``Param

private meta def quoteParam : Param → Lean.Expr
  | .filter name => Lean.mkApp (Lean.mkConst ``Param.filter) (Lean.toExpr name)
  | .val name => Lean.mkApp (Lean.mkConst ``Param.val) (Lean.toExpr name)

private meta def quoteAssignOp : AssignOp → Lean.Expr
  | .pipe => Lean.mkConst ``AssignOp.pipe
  | .set => Lean.mkConst ``AssignOp.set
  | .add => Lean.mkConst ``AssignOp.add
  | .sub => Lean.mkConst ``AssignOp.sub
  | .mul => Lean.mkConst ``AssignOp.mul
  | .div => Lean.mkConst ``AssignOp.div
  | .mod => Lean.mkConst ``AssignOp.mod
  | .definedOr => Lean.mkConst ``AssignOp.definedOr

private meta partial def quoteExpr : Silmaril.Formats.Jq.Expr → Lean.Expr
  | .identity => Lean.mkConst ``Silmaril.Formats.Jq.Expr.identity
  | .lit l => Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.lit) (quoteLiteral l)
  | .pipe lhs rhs =>
    Lean.mkApp2 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.pipe) (quoteExpr lhs) (quoteExpr rhs)
  | .comma lhs rhs =>
    Lean.mkApp2 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.comma) (quoteExpr lhs) (quoteExpr rhs)
  | .field target name opt =>
    Lean.mkApp3 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.field)
      (quoteExpr target) (Lean.toExpr name) (Lean.toExpr opt)
  | .index target idx opt =>
    Lean.mkApp3 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.index)
      (quoteExpr target) (quoteExpr idx) (Lean.toExpr opt)
  | .slice target start? stop? opt =>
    Lean.mkApp4 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.slice)
      (quoteExpr target)
      (quoteOption jqExprTy quoteExpr start?)
      (quoteOption jqExprTy quoteExpr stop?)
      (Lean.toExpr opt)
  | .iter target opt =>
    Lean.mkApp2 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.iter) (quoteExpr target) (Lean.toExpr opt)
  | .optional inner =>
    Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.optional) (quoteExpr inner)
  | .tryCatch body handler? =>
    Lean.mkApp2 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.tryCatch)
      (quoteExpr body) (quoteOption jqExprTy quoteExpr handler?)
  | .array elem? =>
    Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.array) (quoteOption jqExprTy quoteExpr elem?)
  | .object entries =>
    Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.object)
      (quoteList jqObjEntryTy quoteObjEntry entries)
  | .cond p t e =>
    Lean.mkApp3 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.cond)
      (quoteExpr p) (quoteExpr t) (quoteExpr e)
  | .definedOr lhs rhs =>
    Lean.mkApp2 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.definedOr) (quoteExpr lhs) (quoteExpr rhs)
  | .binOp op lhs rhs =>
    Lean.mkApp3 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.binOp)
      (quoteBinOp op) (quoteExpr lhs) (quoteExpr rhs)
  | .neg inner =>
    Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.neg) (quoteExpr inner)
  | .empty => Lean.mkConst ``Silmaril.Formats.Jq.Expr.empty
  | .select pred =>
    Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.select) (quoteExpr pred)
  | .var name =>
    Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.var) (Lean.toExpr name)
  | .bind val pats body =>
    Lean.mkApp3 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.bind)
      (quoteExpr val) (quoteList jqPatternTy quotePattern pats) (quoteExpr body)
  | .reduce source pats init update =>
    Lean.mkApp4 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.reduce)
      (quoteExpr source) (quoteList jqPatternTy quotePattern pats)
      (quoteExpr init) (quoteExpr update)
  | .foreach source pats init update extract =>
    Lean.mkApp5 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.foreach)
      (quoteExpr source) (quoteList jqPatternTy quotePattern pats)
      (quoteExpr init) (quoteExpr update) (quoteOption jqExprTy quoteExpr extract)
  | .defFunc name params body rest =>
    Lean.mkApp4 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.defFunc)
      (Lean.toExpr name) (quoteList jqParamTy quoteParam params) (quoteExpr body) (quoteExpr rest)
  | .update op lhs rhs =>
    Lean.mkApp3 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.update)
      (quoteAssignOp op) (quoteExpr lhs) (quoteExpr rhs)
  | .label name body =>
    Lean.mkApp2 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.label) (Lean.toExpr name) (quoteExpr body)
  | .breakLabel name =>
    Lean.mkApp (Lean.mkConst ``Silmaril.Formats.Jq.Expr.breakLabel) (Lean.toExpr name)
  | .builtin name args =>
    Lean.mkApp2 (Lean.mkConst ``Silmaril.Formats.Jq.Expr.builtin)
      (Lean.toExpr name) (quoteList jqExprTy quoteExpr args)
where
  quoteObjKey : ObjKey Silmaril.Formats.Jq.Expr → Lean.Expr
    | .lit name => Lean.mkApp2 (Lean.mkConst ``ObjKey.lit) jqExprTy (Lean.toExpr name)
    | .expr k => Lean.mkApp2 (Lean.mkConst ``ObjKey.expr) jqExprTy (quoteExpr k)
  quoteObjEntry (e : ObjEntry Silmaril.Formats.Jq.Expr) : Lean.Expr :=
    Lean.mkApp3 (Lean.mkConst ``ObjEntry.mk) jqExprTy (quoteObjKey e.key) (quoteExpr e.val)
  quotePatObjKey : PatObjKey Silmaril.Formats.Jq.Expr → Lean.Expr
    | .lit name => Lean.mkApp2 (Lean.mkConst ``PatObjKey.lit) jqExprTy (Lean.toExpr name)
    | .expr k => Lean.mkApp2 (Lean.mkConst ``PatObjKey.expr) jqExprTy (quoteExpr k)
  quotePatObjEntry : PatObjEntry Silmaril.Formats.Jq.Expr (Pattern Silmaril.Formats.Jq.Expr) → Lean.Expr
    | .field k p =>
      Lean.mkApp4 (Lean.mkConst ``PatObjEntry.field) jqExprTy jqPatternTy
        (quotePatObjKey k) (quotePattern p)
    | .bindVar name p? =>
      Lean.mkApp4 (Lean.mkConst ``PatObjEntry.bindVar) jqExprTy jqPatternTy
        (Lean.toExpr name) (quoteOption jqPatternTy quotePattern p?)
  quotePattern : Pattern Silmaril.Formats.Jq.Expr → Lean.Expr
    | .var name => Lean.mkApp2 (Lean.mkConst ``Pattern.var) jqExprTy (Lean.toExpr name)
    | .array ps =>
      Lean.mkApp2 (Lean.mkConst ``Pattern.array) jqExprTy (quoteList jqPatternTy quotePattern ps)
    | .object es =>
      Lean.mkApp2 (Lean.mkConst ``Pattern.object) jqExprTy
        (quoteList jqPatObjEntryTy quotePatObjEntry es)

private meta def quoteCompiled (c : Compiled) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Compiled.mk) (Lean.toExpr c.source) (quoteExpr c.expr)

/-- Scoped `jq"..."` literal syntax (adjacent to string literal, no whitespace between `jq` and `"`). -/
@[scoped term_parser high] meta def jqLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jq" true >> checkNoWsBefore >> strLit)

/-- Scoped `jq_cert"..."` literal syntax producing a kernel-certified `ParsedQuery`. -/
@[scoped term_parser high] meta def jqCertLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jq_cert" true >> checkNoWsBefore >> strLit)

/-- Elaborate `jq"..."` to `Compiled` (when expected) or `Expr` (default), rejecting parse errors
at elaboration time. -/
@[term_elab jqLit]
meta def elabJqLit : TermElab := fun stx expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match compile text with
  | .error err => throwErrorAt lit m!"{err.render}"
  | .ok c =>
    let wantCompiled ← match expectedType? with
      | some ty => Lean.withoutModifyingState <|
          Lean.Meta.isDefEq ty (Lean.mkConst ``Compiled)
      | none => pure false
    if wantCompiled then
      pure (quoteCompiled c)
    else
      pure (quoteExpr c.expr)

/-- Elaborate `jq_cert"..."` to a `ParsedQuery` whose `parse_eq` proof is kernel-checked by `rfl`. -/
@[term_elab jqCertLit]
meta def elabJqCertLit : TermElab := fun stx _expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match compile text with
  | .error err => throwErrorAt lit m!"{err.render}"
  | .ok c =>
    let qCompiled := quoteCompiled c
    let qExpr := quoteExpr c.expr
    let parseErrTy := Lean.mkConst ``ParseError
    let exceptTy := Lean.mkApp2 (Lean.mkConst ``Except [Lean.Level.zero, Lean.Level.zero])
      parseErrTy jqExprTy
    let okExpr := Lean.mkApp3 (Lean.mkConst ``Except.ok [Lean.Level.zero, Lean.Level.zero])
      parseErrTy jqExprTy qExpr
    let rflProof := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ Lean.Level.zero])
      exceptTy okExpr
    pure (Lean.mkApp2 (Lean.mkConst ``ParsedQuery.mk) qCompiled rflProof)

end Syntax

end Silmaril.Formats.Jq
