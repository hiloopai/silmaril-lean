module

/-!
# A small Lisp over proper S-expressions

This guest semantics is independent of Forsp. Applications evaluate the operator
first, then operands from left to right. A returned function carries its defining
environment. Only the empty list is false.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp

/-- Program input and quotable data share exactly this alphabet. -/
inductive Datum where
  | num (n : Int)
  | sym (name : String)
  | list (items : List Datum)
  deriving Repr, BEq

structure Lambda where
  self : Option String
  param : String
  body : Datum
  deriving Repr, BEq

/-- A view of just the outermost form. Subexpressions stay raw data. -/
inductive Form where
  | literal (d : Datum)
  | quote (d : Datum)
  | var (name : String)
  | lam (fn : Lambda)
  | branch (test yes no : Datum)
  | app (fn : Datum) (args : List Datum)
  | invalid
  deriving Repr, BEq

def Datum.view : Datum → Form
  | .sym x => .var x
  | .list (.sym "quote" :: args) =>
    match args with
    | [d] => .quote d
    | _ => .invalid
  | .list (.sym "lambda" :: args) =>
    match args with
    | [.list [.sym x], body] => .lam ⟨none, x, body⟩
    | _ => .invalid
  | .list (.sym "rec" :: args) =>
    match args with
    | [.sym f, .list [.sym x], body] => .lam ⟨some f, x, body⟩
    | _ => .invalid
  | .list (.sym "if" :: args) =>
    match args with
    | [test, yes, no] => .branch test yes no
    | _ => .invalid
  | .list (fn :: args) => .app fn args
  | d => .literal d

inductive Value where
  | datum (d : Datum)
  | builtin (name : String)
  | closure (fn : Lambda) (env : List (String × Value))
  deriving Repr, BEq

abbrev Env := List (String × Value)

def Value.truth : Value → Bool
  | .datum (.list []) => false
  | _ => true

inductive Fault where
  | badForm
  | unbound (name : String)
  | notCallable
  | arity
  | expectedData
  | primitive (name message : String)
  deriving Repr, BEq

/-- The primitive interface cannot return closures or continuation frames. -/
abbrev Profile := String → Option (List Datum → Except String Datum)

def resolve (p : Profile) (x : String) (env : Env) : Except Fault Value :=
  match env.lookup x with
  | some v => .ok v
  | none => if (p x).isSome then .ok (.builtin x) else .error (.unbound x)

def invoke (p : Profile) (x : String) (args : List Value) : Except Fault Value := do
  let some op := p x | throw (.unbound x)
  let ds ← args.mapM fun
    | .datum d => pure d
    | _ => throw .expectedData
  match op ds with
  | .ok d => return .datum d
  | .error msg => throw (.primitive x msg)

def bind (key : Option String) (v : Value) (env : Env) : Env :=
  match key with
  | some x => (x, v) :: env
  | none => env

/-- A call saves the caller's environment for operand evaluation. -/
inductive Kont where
  | halt
  | branch (yes no : Datum) (env : Env) (k : Kont)
  | call (args : List Datum) (env : Env) (k : Kont)
  | collect (fn : Value) (rest : List Datum) (rev : List Value) (env : Env) (k : Kont)
  deriving Repr, BEq

/-- The first three constructors are resumable. The last two are absorbing. -/
inductive State where
  | eval (e : Datum) (env : Env) (k : Kont)
  | ret (v : Value) (k : Kont)
  | args (fn : Value) (rest : List Datum) (rev : List Value) (env : Env) (k : Kont)
  | done (v : Value)
  | error (e : Fault)
  deriving Repr, BEq

def State.start (e : Datum) : State := .eval e [] .halt

def State.reply (r : Except Fault Value) (k : Kont) : State :=
  match r with
  | .ok v => .ret v k
  | .error e => .error e

def State.terminal : State → Bool
  | .done _ | .error _ => true
  | _ => false

/-- One transition, including the final return. Error detection is a transition. -/
def step (p : Profile) : State → State
  | .eval e env k =>
    match e.view with
    | .literal d | .quote d => .ret (.datum d) k
    | .var x => .reply (resolve p x env) k
    | .lam fn => .ret (.closure fn env) k
    | .branch test yes no => .eval test env (.branch yes no env k)
    | .app f es => .eval f env (.call es env k)
    | .invalid => .error .badForm
  | .ret v .halt => .done v
  | .ret v (.branch yes no env k) => .eval (if v.truth then yes else no) env k
  | .ret v (.call es env k) => .args v es [] env k
  | .ret v (.collect f es vs env k) => .args f es (v :: vs) env k
  | .args f (e :: es) vs env k => .eval e env (.collect f es vs env k)
  | .args f [] vs _ k =>
    match f with
    | .datum _ => .error .notCallable
    | .builtin x => .reply (invoke p x vs.reverse) k
    | .closure fn saved =>
      match vs with
      | [v] => .eval fn.body ((fn.param, v) :: bind fn.self f saved) k
      | _ => .error .arity
  | s => s

/-- Observe at most `n` transitions. A live result is the full suspended state. -/
def run (p : Profile) : Nat → State → State
  | 0, s => s
  | n + 1, s => if s.terminal then s else run p n (step p s)

/-- Finite execution with arbitrary fuel. No interpretation of an exhausted
budget as divergence is needed. -/
inductive Reaches (p : Profile) : State → State → Prop where
  | refl (s) : Reaches p s s
  | next {s t} (live : s.terminal = false) (tail : Reaches p (step p s) t) : Reaches p s t

end Silmaril.Calculi.ForspLisp
