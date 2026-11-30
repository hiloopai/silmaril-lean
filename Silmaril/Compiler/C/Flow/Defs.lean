module

/-! A deterministic execution shell for compact C dialects. The dialect owns
types, values, storage and errors. This shell owns ordering and early return. -/

@[expose] public section
namespace Silmaril.Compiler.C.Flow

variable {Decl Expr State Value Stop Result Next : Type}
  {Decl' Expr' State' Value' Stop' : Type}

abbrev Step (State Stop Result : Type) := State → Except Stop (Result × State)

def Step.pure (result : Result) : Step State Stop Result :=
  fun state => .ok (result, state)

def Step.bind (first : Step State Stop Result)
    (next : Result → Step State Stop Next) : Step State Stop Next :=
  fun state =>
    match first state with
    | .ok (value, updated) => next value updated
    | .error failure => .error failure

structure Semantics (Decl Expr State Value Stop : Type) where
  eval : Expr → Step State Stop Value
  initLocal : Decl → Value → Step State Stop Unit
  truth : Value → Step State Stop Bool

/-- Ordered initialized declarations. The descriptor need not be the type of
the initializer; the dialect can convert the value when initializing storage. -/
abbrev Decls (Decl Expr : Type) := List (Decl × Expr)

def Decls.run (sem : Semantics Decl Expr State Value Stop) :
    Decls Decl Expr → Step State Stop Unit
  | [] => Step.pure ()
  | (decl, init) :: rest =>
    (sem.eval init).bind fun value => (sem.initLocal decl value).bind fun _ => run sem rest

inductive Control (Value : Type) where
  | next
  | returned (value : Value)
  deriving DecidableEq, Repr

inductive Stmt (Decl Expr : Type) where
  | skip
  | ret (value : Expr)
  | declare (decls : Decls Decl Expr)
  | branch (test : Expr) (yes no : Stmt Decl Expr)
  | seq (first rest : Stmt Decl Expr)

/-- A sequence continues only on fallthrough. `.declare` is an explicit state
extension, not a C lexical block: there is no implicit scope exit or cleanup. -/
def Stmt.run (sem : Semantics Decl Expr State Value Stop) :
    Stmt Decl Expr → Step State Stop (Control Value)
  | .skip => Step.pure .next
  | .ret expr => (sem.eval expr).bind fun value => Step.pure (.returned value)
  | .declare decls => (decls.run sem).bind fun _ => Step.pure .next
  | .branch test yes no =>
    (sem.eval test).bind fun value =>
      (sem.truth value).bind fun takeYes => if takeYes then yes.run sem else no.run sem
  | .seq first rest =>
    (first.run sem).bind fun
      | .next => rest.run sem
      | .returned value => Step.pure (.returned value)

structure Body (Decl Expr : Type) where
  decls : Decls Decl Expr
  code : Stmt Decl Expr

def Body.toStmt (body : Body Decl Expr) : Stmt Decl Expr := .seq (.declare body.decls) body.code

def Body.run (sem : Semantics Decl Expr State Value Stop)
    (body : Body Decl Expr) : Step State Stop (Control Value) :=
  (body.decls.run sem).bind fun _ => body.code.run sem

/-- Exact agreement up to relations on success and stop. This is not trace
inclusion: a stop on one side must match a stop on the other. -/
def ResultRel (state : State → State' → Prop) (stop : Stop → Stop' → Prop)
    (value : Value → Value' → Prop) :
    Except Stop (Value × State) → Except Stop' (Value' × State') → Prop
  | .ok (lhs, src), .ok (rhs, dst) => value lhs rhs ∧ state src dst
  | .error lhs, .error rhs => stop lhs rhs
  | _, _ => False

def Step.Agrees (state : State → State' → Prop) (stop : Stop → Stop' → Prop)
    (value : Value → Value' → Prop) (left : Step State Stop Value) (right : Step State' Stop' Value') :
    Prop :=
  ∀ ⦃src dst⦄, state src dst → ResultRel state stop value (left src) (right dst)

/-- Relational composition in execution order. The intermediate witness is
required, not inferred from unrelated endpoint states. -/
abbrev Via {Source Middle Target : Type} (first : Source → Middle → Prop)
    (second : Middle → Target → Prop) (src : Source) (dst : Target) : Prop :=
  ∃ middle, first src middle ∧ second middle dst

def Control.Rel (value : Value → Value' → Prop) : Control Value → Control Value' → Prop
  | .next, .next => True
  | .returned lhs, .returned rhs => value lhs rhs
  | _, _ => False

inductive Decls.Rel (decl : Decl → Decl' → Prop) (expr : Expr → Expr' → Prop) :
    Decls Decl Expr → Decls Decl' Expr' → Prop where
  | nil : Rel decl expr [] []
  | cons {lhs : Decl} {rhs : Decl'} {init : Expr} {init' : Expr'}
      {rest : Decls Decl Expr} {rest' : Decls Decl' Expr'} :
      decl lhs rhs → expr init init' → Rel decl expr rest rest' →
      Rel decl expr ((lhs, init) :: rest) ((rhs, init') :: rest')

inductive Stmt.Rel (decl : Decl → Decl' → Prop) (expr : Expr → Expr' → Prop) :
    Stmt Decl Expr → Stmt Decl' Expr' → Prop where
  | skip : Rel decl expr .skip .skip
  | ret {lhs : Expr} {rhs : Expr'} : expr lhs rhs → Rel decl expr (.ret lhs) (.ret rhs)
  | declare {lhs : Decls Decl Expr} {rhs : Decls Decl' Expr'} :
      Decls.Rel decl expr lhs rhs → Rel decl expr (.declare lhs) (.declare rhs)
  | branch {test : Expr} {test' : Expr'} {yes no : Stmt Decl Expr} {yes' no' : Stmt Decl' Expr'} :
      expr test test' → Rel decl expr yes yes' → Rel decl expr no no' →
      Rel decl expr (.branch test yes no) (.branch test' yes' no')
  | seq {first rest : Stmt Decl Expr} {first' rest' : Stmt Decl' Expr'} :
      Rel decl expr first first' → Rel decl expr rest rest' →
      Rel decl expr (.seq first rest) (.seq first' rest')

structure Semantics.Agrees
    (left : Semantics Decl Expr State Value Stop) (right : Semantics Decl' Expr' State' Value' Stop')
    (decl : Decl → Decl' → Prop) (expr : Expr → Expr' → Prop)
    (state : State → State' → Prop) (stop : Stop → Stop' → Prop)
    (value : Value → Value' → Prop) : Prop where
  eval : ∀ ⦃lhs rhs⦄, expr lhs rhs → Step.Agrees state stop value (left.eval lhs) (right.eval rhs)
  initLocal : ∀ ⦃lhs rhs⦄, decl lhs rhs → ∀ ⦃val val'⦄, value val val' →
    Step.Agrees state stop Eq (left.initLocal lhs val) (right.initLocal rhs val')
  truth : ∀ ⦃val val'⦄, value val val' → Step.Agrees state stop Eq (left.truth val) (right.truth val')

end Silmaril.Compiler.C.Flow
