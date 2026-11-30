module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Defs

/-!
# POPL 2020 expressions and head reduction

The grammar and static function table follow the frozen
[`lang_base.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang_base.v#L113).
Named substitution takes a result, which is closed by construction. Formal
arguments are substituted in source order, including anonymous and repeated
binders. Calls take values, whereas let accepts both values and places.
See [`subst` and `subst_l`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/expr_semantics.v#L10).

The exact redex shapes embed the scalar and borrow memory rules from `HeadStep`.
Pure reduction and synchronization follow
[`pure_expr_step`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/expr_semantics.v#L272)
and [`head_step`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L331).
Every head step emits one event and spawns zero expressions.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

inductive BinOp where
  | add | sub | eq | lt | le | offset

inductive Binder where
  | anon
  | named (name : String)

/-- Extend a scope only for a named binder. -/
def Binder.bind (binder : Binder) (scope : List String) : List String :=
  match binder with
  | .anon => scope
  | .named name => name :: scope

inductive Expr where
  | value (value : Value)
  | var (name : String)
  | call (callee : Expr) (args : List Expr)
  | initCall (body : Expr)
  | endCall (body : Expr)
  | proj (value index : Expr)
  | conc (left right : Expr)
  | binOp (op : BinOp) (left right : Expr)
  | place (base : Location) (tag : Tag) (ty : PointeeType)
  | deref (ptr : Expr) (ty : PointeeType)
  | ref (place : Expr)
  | copy (place : Expr)
  | write (place value : Expr)
  | alloc (ty : PointeeType)
  | free (place : Expr)
  | retag (ptr : Expr) (pointer : PointerKind) (ty : PointeeType) (kind : RetagKind)
  | letE (binder : Binder) (rhs body : Expr)
  | case (index : Expr) (branches : List Expr)

inductive Result where
  | value (value : Value)
  | place (base : Location) (tag : Tag) (ty : PointeeType)

def Result.toExpr : Result → Expr
  | .value v => .value v
  | .place base tag ty => .place base tag ty

def Expr.toResult : Expr → Option Result
  | .value v => some (.value v)
  | .place base tag ty => some (.place base tag ty)
  | _ => none

def Expr.toValue : Expr → Option Value
  | .value v => some v
  | _ => none

mutual
/-- Closure and the chosen tag condition are checked throughout the syntax,
including unevaluated call arguments, continuations and case branches. -/
def Expr.Valid (scope : List String) (tagOk : Tag → Prop) : Expr → Prop
  | .value v => ∀ base tag, Scalar.ptr base tag ∈ v → tagOk tag
  | .var name => name ∈ scope
  | .place _ tag _ => tagOk tag
  | .alloc _ => True
  | .initCall e | .endCall e | .deref e _ | .ref e | .copy e | .free e | .retag e _ _ _ =>
    e.Valid scope tagOk
  | .proj e₁ e₂ | .conc e₁ e₂ | .binOp _ e₁ e₂ | .write e₁ e₂ =>
    e₁.Valid scope tagOk ∧ e₂.Valid scope tagOk
  | .letE binder rhs body => rhs.Valid scope tagOk ∧ body.Valid (binder.bind scope) tagOk
  | .call e es | .case e es => e.Valid scope tagOk ∧ Expr.listValid scope tagOk es
termination_by structural e => e

def Expr.listValid (scope : List String) (tagOk : Tag → Prop) : List Expr → Prop
  | [] => True
  | e :: es => e.Valid scope tagOk ∧ Expr.listValid scope tagOk es
termination_by structural es => es
end

def Expr.Closed (e : Expr) (scope : List String) : Prop :=
  e.Valid scope (fun _ => True)

def Expr.Wf (e : Expr) (scope : List String) (nextTag : Nat) : Prop :=
  e.Valid scope (·.Included nextTag)

def Result.Wf (result : Result) (nextTag : Nat) : Prop :=
  match result with
  | .value v => ValueTagsIncluded v nextTag
  | .place _ tag _ => tag.Included nextTag

mutual
/-- Substitute a closed result, as in the let and call head rules. -/
def Expr.subst (name : String) (replacement : Result) : Expr → Expr
  | .var x => if x = name then replacement.toExpr else .var x
  | .call e es => .call (e.subst name replacement) (Expr.substList name replacement es)
  | .initCall e => .initCall (e.subst name replacement)
  | .endCall e => .endCall (e.subst name replacement)
  | .proj e₁ e₂ => .proj (e₁.subst name replacement) (e₂.subst name replacement)
  | .conc e₁ e₂ => .conc (e₁.subst name replacement) (e₂.subst name replacement)
  | .binOp op e₁ e₂ => .binOp op (e₁.subst name replacement) (e₂.subst name replacement)
  | .deref e ty => .deref (e.subst name replacement) ty
  | .ref e => .ref (e.subst name replacement)
  | .copy e => .copy (e.subst name replacement)
  | .write e₁ e₂ => .write (e₁.subst name replacement) (e₂.subst name replacement)
  | .free e => .free (e.subst name replacement)
  | .retag e pointer ty kind => .retag (e.subst name replacement) pointer ty kind
  | .letE binder rhs body =>
    .letE binder (rhs.subst name replacement)
      (match binder with
      | .anon => body.subst name replacement
      | .named x => if x = name then body else body.subst name replacement)
  | .case e es => .case (e.subst name replacement) (Expr.substList name replacement es)
  | .value v => .value v
  | .place base tag ty => .place base tag ty
  | .alloc ty => .alloc ty
termination_by structural e => e

def Expr.substList (name : String) (replacement : Result) : List Expr → List Expr
  | [] => []
  | e :: es => e.subst name replacement :: Expr.substList name replacement es
termination_by structural es => es
end

def Binder.subst (binder : Binder) (replacement : Result) (body : Expr) : Expr :=
  match binder with
  | .anon => body
  | .named name => body.subst name replacement

def Expr.substArgs : List Binder → List Value → Expr → Option Expr
  | [], [], body => some body
  | binder :: binders, v :: values, body =>
    Expr.substArgs binders values (binder.subst (.value v) body)
  | _, _, _ => none

structure FunctionDef where
  binders : List Binder
  body : Expr
  closed : body.Closed (binders.foldr Binder.bind [])

abbrev FunctionEnv := Std.ExtHashMap String FunctionDef

/-- Each function body has bounded tags under its formal-parameter scope. -/
def FunctionEnv.Wf (fns : FunctionEnv) (nextTag : Nat) : Prop :=
  ∀ (name : String) (fn : FunctionDef), fns[name]? = some fn → fn.body.Wf (fn.binders.foldr Binder.bind []) nextTag

/-- Pointer equality can give either answer for distinct addresses when at least
one address is unallocated. The borrow tag is ignored by this comparison. -/
inductive ScalarEq (heap : Heap) : Scalar → Scalar → Prop where
  | int (z : Int) : ScalarEq heap (.int z) (.int z)
  | ptr (loc : Location) (left right : Tag) : ScalarEq heap (.ptr loc left) (.ptr loc right)
  | unallocLeft {l r left right} (missing : heap[l]? = none) :
      ScalarEq heap (.ptr l left) (.ptr r right)
  | unallocRight {l r left right} (missing : heap[r]? = none) :
      ScalarEq heap (.ptr l left) (.ptr r right)

inductive ScalarNe : Scalar → Scalar → Prop where
  | int {l r : Int} (ne : l ≠ r) : ScalarNe (.int l) (.int r)
  | ptr {l r : Location} {left right : Tag} (ne : l ≠ r) :
      ScalarNe (.ptr l left) (.ptr r right)
  | nullLeft (loc : Location) (tag : Tag) : ScalarNe (.int 0) (.ptr loc tag)
  | nullRight (loc : Location) (tag : Tag) : ScalarNe (.ptr loc tag) (.int 0)

inductive BinOpEval (heap : Heap) : BinOp → Scalar → Scalar → Scalar → Prop where
  | add (l r : Int) : BinOpEval heap .add (.int l) (.int r) (.int (l + r))
  | sub (l r : Int) : BinOpEval heap .sub (.int l) (.int r) (.int (l - r))
  | lt (l r : Int) : BinOpEval heap .lt (.int l) (.int r) (.int (if l < r then 1 else 0))
  | le (l r : Int) : BinOpEval heap .le (.int l) (.int r) (.int (if l ≤ r then 1 else 0))
  | eqTrue {l r} (eq : ScalarEq heap l r) : BinOpEval heap .eq l r (.int 1)
  | eqFalse {l r} (ne : ScalarNe l r) : BinOpEval heap .eq l r (.int 0)
  | offset (base : Location) (delta : Int) (tag : Tag) :
      BinOpEval heap .offset (.ptr base tag) (.int delta) (.ptr (base.shift delta) tag)

inductive PureEvent where
  | silent
  | newCall (name : String)

inductive PureExprStep (fns : FunctionEnv) (heap : Heap) : Expr → PureEvent → Expr → Prop where
  | binOp {op l r result} (eval : BinOpEval heap op l r result) :
      PureExprStep fns heap (.binOp op (.value [l]) (.value [r])) .silent (.value [result])
  | proj {index : Int} {value scalar} (nonneg : 0 ≤ index)
      (found : value[index.toNat]? = some scalar) :
      PureExprStep fns heap (.proj (.value value) (.value [.int index])) .silent (.value [scalar])
  | conc (l r : Value) :
      PureExprStep fns heap (.conc (.value l) (.value r)) .silent (.value (l ++ r))
  | ref (base : Location) (tag : Tag) (ty : PointeeType) :
      PureExprStep fns heap (.ref (.place base tag ty)) .silent (.value [.ptr base tag])
  | deref (base : Location) (tag : Tag) (ty : PointeeType) :
      PureExprStep fns heap (.deref (.value [.ptr base tag]) ty) .silent (.place base tag ty)
  | letE (binder : Binder) (rhs : Result) (body : Expr) :
      PureExprStep fns heap (.letE binder rhs.toExpr body) .silent (binder.subst rhs body)
  | case {index : Int} {branches result} (nonneg : 0 ≤ index)
      (found : branches[index.toNat]? = some result) :
      PureExprStep fns heap (.case (.value [.int index]) branches) .silent result
  | call {name fn values body} (lookup : fns[name]? = some fn)
      (subst : Expr.substArgs fn.binders values fn.body = some body) :
      PureExprStep fns heap (.call (.value [.fnPtr name]) (values.map Expr.value))
        (.newCall name) (.endCall (.initCall body))

/-- Embed the seven paired memory rules at their source redexes and results.
A continuation carries the expression exposed by `InitCallBS`. -/
def HeadExpr.toExpr : HeadExpr Expr → Expr
  | .value v => .value v
  | .place base tag ty => .place base tag ty
  | .alloc ty => .alloc ty
  | .initCall body => .initCall body
  | .continuation body => body
  | .endCall v => .endCall (.value v)
  | .copy base tag ty => .copy (.place base tag ty)
  | .write base tag ty v => .write (.place base tag ty) (.value v)
  | .free base tag ty => .free (.place base tag ty)
  | .retag base parent pointer ty kind => .retag (.value [.ptr base parent]) pointer ty kind

inductive ExprEvent where
  | pure (event : PureEvent)
  | memory (event : HeadEvent)

/-- One head reduction with the implicit singleton observation and empty spawn list. -/
inductive HeadStep (fns : FunctionEnv) (before : State) :
    Expr → ExprEvent → State → Expr → Prop where
  | pure {redex event result} (step : PureExprStep fns before.memory.heap redex event result) :
      HeadStep fns before redex (.pure event) before result
  | memory {redex result : HeadExpr Expr} {event after}
      (step : MemoryHeadStep before redex event after result) :
      HeadStep fns before redex.toExpr (.memory event) after result.toExpr

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
