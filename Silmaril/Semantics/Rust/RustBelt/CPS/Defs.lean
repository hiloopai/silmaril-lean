module

public import Silmaril.Semantics.Rust.RustBelt.Operational.Defs

/-!
# POPL 2018 λRust core and CPS bindings

[Paper §3.1](https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf) presents the typed CPS
grammar of paths, instructions and function bodies. [Appendix §§1.1–1.3, Figs. 1–2]
(https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf) gives the core and its derived forms.
This module follows [frozen `lang.v`, lines 16–190](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L16).
The core includes poison, explicit anonymous binders, ordered memory operations
(including the internal second non-atomic phase), CAS and fork. Booleans are integer
literals and path projection uses `BinOp OffsetOp`, with an expression as offset.
The core uses one name space for program and continuation variables. Applications
cover both jumps and calls. Appendix §1.3 passes the return continuation first.
The artifact's [`call:` notation](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/notation.v#L90)
passes a wrapper that sequences `Endlft` before jumping to that continuation.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Operational (Literal Order)

inductive Binder where
  | anon
  | named (name : String)
  deriving DecidableEq

def Binder.name? : Binder → Option String
  | .anon => none
  | .named name => some name

/-- `cons_binder` and `app_binder` add named binders to the scope. -/
def Binder.names (binders : List Binder) : List String :=
  binders.filterMap Binder.name?

inductive BinOp where
  | plus
  | minus
  | le
  | eq
  | offset
  deriving DecidableEq

/-- The artifact's `expr`. In `free size address` the size operand comes first. -/
inductive Expr where
  | var (name : String)
  | lit (literal : Literal)
  | recursive (self : Binder) (params : List Binder) (body : Expr)
  | binOp (op : BinOp) (left right : Expr)
  | app (fn : Expr) (args : List Expr)
  | read (order : Order) (address : Expr)
  | write (order : Order) (address value : Expr)
  | cas (address expected replacement : Expr)
  | alloc (size : Expr)
  | free (size address : Expr)
  | case (scrutinee : Expr) (branches : List Expr)
  | fork (child : Expr)

namespace Expr

/-- `funrec` puts the return continuation before the other parameters (Appendix §1.3). -/
def funRec (self : Binder) (params : List Binder) (ret : Binder) (body : Expr) : Expr :=
  .recursive self (ret :: params) body

/-- `Let` from pinned `lang.v` lines 645–648. -/
def letIn (binder : Binder) (rhs body : Expr) : Expr :=
  .app (.recursive .anon [binder] body) [rhs]

/-- `letcont` from pinned [`notation.v` lines 83–85](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/notation.v#L83).
The continuation name binds in its own body and in the enclosing body. -/
def letCont (name : Binder) (params : List Binder) (contBody body : Expr) : Expr :=
  letIn name (.recursive name params contBody) body

mutual
  /-- `is_closed`: every free name occurs in the supplied scope. -/
  def isClosed (scope : List String) : Expr → Bool
    | .var name => decide (name ∈ scope)
    | .lit _ => true
    | .recursive self params body => isClosed (Binder.names (self :: params) ++ scope) body
    | .binOp _ lhs rhs | .write _ lhs rhs | .free lhs rhs =>
        isClosed scope lhs && isClosed scope rhs
    | .app fn args | .case fn args => isClosed scope fn && areClosed scope args
    | .read _ address | .alloc address | .fork address => isClosed scope address
    | .cas address expected replacement =>
        isClosed scope address && isClosed scope expected && isClosed scope replacement
  termination_by structural e => e

  def areClosed (scope : List String) : List Expr → Bool
    | [] => true
    | e :: es => isClosed scope e && areClosed scope es
  termination_by structural es => es
end

abbrev Closed (scope : List String) (e : Expr) : Prop := e.isClosed scope = true

mutual
  /-- `subst` shadows the replaced name at recursive binders and parameters.
  A closed replacement avoids capture. The raw expression operation also preserves
  the artifact's behavior on open replacements. -/
  def subst (e : Expr) (name : String) (replacement : Expr) : Expr :=
    match e with
    | .var x => if x = name then replacement else .var x
    | .lit literal => .lit literal
    | .recursive self params body =>
        .recursive self params
          (if name ∈ Binder.names (self :: params) then body else subst body name replacement)
    | .binOp op lhs rhs => .binOp op (subst lhs name replacement) (subst rhs name replacement)
    | .app fn args => .app (subst fn name replacement) (substEach name replacement args)
    | .read order address => .read order (subst address name replacement)
    | .write order address value =>
        .write order (subst address name replacement) (subst value name replacement)
    | .cas address expected value =>
        .cas (subst address name replacement) (subst expected name replacement)
          (subst value name replacement)
    | .alloc size => .alloc (subst size name replacement)
    | .free size address => .free (subst size name replacement) (subst address name replacement)
    | .case scrutinee branches =>
        .case (subst scrutinee name replacement) (substEach name replacement branches)
    | .fork child => .fork (subst child name replacement)
  termination_by structural e

  def substEach (name : String) (replacement : Expr) : List Expr → List Expr
    | [] => []
    | e :: es => subst e name replacement :: substEach name replacement es
  termination_by structural es => es
end

/-- `subst'`: an anonymous binder consumes its operand without binding a name. -/
def substBinder (binder : Binder) (replacement e : Expr) : Expr :=
  match binder with
  | .anon => e
  | .named name => subst e name replacement

/-- `subst_l`: the lists must have equal length. Substitutions run from right to left,
so the last occurrence of a repeated binder wins when the replacements are closed. -/
def substList (binders : List Binder) (replacements : List Expr) (e : Expr) : Option Expr :=
  match binders, replacements with
  | [], [] => some e
  | binder :: bs, replacement :: rs => (substList bs rs e).map (substBinder binder replacement)
  | _, _ => none

end Expr

/-- A recursive expression is a value exactly when its body closes under its own binders.
See pinned `lang.v` lines 92–110. -/
inductive Value where
  | lit (literal : Literal)
  | recursive (self : Binder) (params : List Binder) (body : Expr)
      (closed : body.Closed (Binder.names (self :: params)))

def Value.toExpr : Value → Expr
  | .lit literal => .lit literal
  | .recursive self params body _ => .recursive self params body

def Expr.toValue : Expr → Option Value
  | .lit literal => some (.lit literal)
  | .recursive self params body =>
      if h : body.Closed (Binder.names (self :: params)) then some (.recursive self params body h)
      else none
  | _ => none

/-- Value substitution through the same right fold as `subst_v`. Here the arity
check is expressed by the result option in place of the source vector index. -/
def Expr.substValues (binders : List Binder) (values : List Value) (e : Expr) : Option Expr :=
  e.substList binders (values.map Value.toExpr)

/-- The BetaS and CaseS clauses of pinned [`head_step`]
(https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L262)
and Appendix Fig. 2 (O-app and O-case). Both clauses preserve the heap and spawn no
threads. BetaS checks each argument and closure of the callee, and substitution checks
arity. CaseS checks the signed index before converting it to a natural and selects the
branch by lookup. The other head rules require a separate transition relation. -/
inductive ControlStep : Expr → Expr → Prop where
  | beta {self params body args result} :
      (∀ arg ∈ args, (Expr.toValue arg).isSome = true) →
      body.Closed (Binder.names (self :: params)) →
      body.substList (self :: params) (.recursive self params body :: args) = some result →
      ControlStep (.app (.recursive self params body) args) result
  | case {tag : Int} {branches result} :
      0 ≤ tag →
      branches[tag.toNat]? = some result →
      ControlStep (.case (.lit (.int tag)) branches) result

/-- The frames in pinned `lang.v` lines 117–150. Earlier operands in a frame are values;
the hole is never under a binder, in a case branch, or inside a fork. The right
`free` frame requires a value on the left, as in `FreeRCtx` of the artifact. -/
inductive ContextItem where
  | binOpL (op : BinOp) (rhs : Expr)
  | binOpR (op : BinOp) (lhs : Value)
  | appL (args : List Expr)
  | appR (fn : Value) (evaluated : List Value) (remaining : List Expr)
  | read (order : Order)
  | writeL (order : Order) (value : Expr)
  | writeR (order : Order) (address : Value)
  | casL (expected replacement : Expr)
  | casM (address : Value) (replacement : Expr)
  | casR (address expected : Value)
  | alloc
  | freeL (address : Expr)
  | freeR (size : Value)
  | case (branches : List Expr)

def ContextItem.fill : ContextItem → Expr → Expr
  | .binOpL op rhs, e => .binOp op e rhs
  | .binOpR op lhs, e => .binOp op lhs.toExpr e
  | .appL args, e => .app e args
  | .appR fn evaluated remaining, e => .app fn.toExpr (evaluated.map Value.toExpr ++ e :: remaining)
  | .read order, e => .read order e
  | .writeL order value, e => .write order e value
  | .writeR order address, e => .write order address.toExpr e
  | .casL expected replacement, e => .cas e expected replacement
  | .casM address replacement, e => .cas address.toExpr e replacement
  | .casR address expected, e => .cas address.toExpr expected.toExpr e
  | .alloc, e => .alloc e
  | .freeL address, e => .free e address
  | .freeR size, e => .free size.toExpr e
  | .case branches, e => .case e branches

/-- A context lists its frames from innermost to outermost, as in Iris `ectxi_language`. -/
abbrev Context := List ContextItem

def Context.fill (context : Context) (e : Expr) : Expr :=
  context.foldl (fun hole frame => frame.fill hole) e

end Silmaril.Semantics.Rust.RustBelt.CPS
