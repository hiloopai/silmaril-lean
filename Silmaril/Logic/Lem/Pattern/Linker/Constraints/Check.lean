module

public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Use
public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch

/-! # Propose types from patterns and resolved arm bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints

open Core Elaboration
open Directives.Linker (ordinaryWorld hintExpr)
open Inference.Pattern (arrow encode rigid)

variable {n : Nat} {w : World} {obs : @Observations w.types}

/-- Use the same signatures as the inline checker. This permits a
marked constructor or ordinary function to constrain its neighbours.
Do not infer dictionary arguments or choose between tuple instances. -/
def resolve? (w : World) (ns : Namespace) (l : Bindings n) (start : Nat) (e : Surface.Expr) :
    Option (Use (ordinaryWorld w) ns n e) := do
  guard (Classes.Adapter.implicitUse ns (4 * e.span.stop.offset + 1) e == some false)
  let ⟨u, h⟩ ← hintExpr w ns (l.map Prod.fst) e
  return ⟨l, start, u, h⟩

structure Shape (n : Nat) where
  next : Nat
  equations : Equations n := []

abbrev Collect (n : Nat) := StateT (Shape n) Option

def reserve (k : Nat) : Collect n Nat := fun s => some (s.next, {s with next := s.next + k})

def fresh : Collect n (TypeExpr n) := do return .var (← reserve 1)

def unify (a b : TypeExpr n) : Collect n Unit :=
  modify fun s => {s with equations := (a, b) :: s.equations}

def tuple (a b : TypeExpr n) : TypeExpr n := .con .prod (Fin.cases a fun _ => b)

def product (ts : List (TypeExpr n)) : Option (TypeExpr n) := do
  let last :: rest := ts.reverse | none
  return rest.foldl (fun t x => tuple x t) last

def sequence (a : TypeExpr n) : TypeExpr n := .con .list fun _ => a

abbrev Visit (n : Nat) := TypeExpr n → Collect n (Bindings n)

/-- Allocate in source order and build the binder scope nearest first. -/
def arguments (fs : List (Visit n)) : Collect n (List (TypeExpr n) × Bindings n) := do
  let args ← fs.mapM fun f => do
    let a ← fresh
    return (a, ← f a)
  return (args.map Prod.fst, args.reverse.flatMap Prod.snd)

variable (R : @Resolver w.types obs _ w.runtime n) (ns : Namespace)

/-- The constraint pass reads types only. Pattern specialization and coverage
must still use the enclosing policy's actual operations. -/
structure Queries (n : Nat) where
  arity? : Surface.Path → Option Nat
  literal? : Surface.Literal → Option (Ty n)
  annotation? : Surface.Ty → Option (Ty n)

def queries : Queries n :=
  let _ := w.types
  ⟨fun p => (R.head? p).map (·.arity), literalType? R, R.annotation?⟩

/-- This uses only visible ordinary constructor schemes. The policy still
has to supply a certified view when checking the proposed type. -/
def applicationUsing (w : World) (ns : Namespace) (q : Queries n) (outer : List String)
    (path : Surface.Path) (fs : List (Visit n)) : Visit n := fun a => do
  let bare := path.rest.isEmpty
  let head := if bare && outer.contains path.root.val then none else q.arity? path
  if let some arity := head then
    if arity == fs.length then
      let some k := ns.constructorAt (components path) | failure
      let some ⟨s, _⟩ := w.lookup k | failure
      let ctor := Inference.instantiate s (← reserve s.arity)
      let (ts, bs) ← arguments fs
      unify ctor (ts.foldr arrow a)
      return bs
  guard (bare && fs.isEmpty)
  return [(path.root.val, a)]

def application (outer : List String) (path : Surface.Path) (fs : List (Visit n)) : Visit n :=
  applicationUsing w ns (queries R) outer path fs

/-- All siblings see the same inherited names. Only the arm body sees
new binders. Unsupported forms decline the entire proposal. -/
def visitUsing (w : World) (ns : Namespace) (read : Queries n) (numeric : Bool)
    (outer : List String) (p : Surface.Pattern) : Visit n :=
  match p with
  | ⟨_, .wild⟩ => fun _ => pure []
  | ⟨_, .lit (.num ..)⟩ => fun _ => do guard numeric; return []
  | ⟨_, .add x _⟩ => fun a => do guard numeric; return [(x.val, a)]
  | ⟨_, .lit lit⟩ => fun a => do
    let some t := read.literal? lit | failure
    unify a (encode rigid t)
    return []
  | ⟨_, .paren q⟩ => visitUsing w ns read numeric outer q
  | ⟨_, .typed q ty⟩ => fun a => do
    if let some t := read.annotation? ty then
      unify a (encode rigid t)
    else
      guard (simple p).isSome
      let some ⟨sig, _⟩ := PartialDomain.read ns (4 * ty.span.stop.offset + 1) ty | failure
      unify a (Inference.instantiate sig.scheme (← reserve sig.scheme.arity))
    visitUsing w ns read numeric outer q a
  | ⟨_, .alias q x⟩ => fun a => do return (x.val, a) :: (← visitUsing w ns read numeric outer q a)
  | ⟨_, .app path args⟩ => applicationUsing w ns read outer path (args.map (visitUsing w ns read numeric outer))
  | ⟨_, .tuple ps⟩ => fun a => do
    let (ts, bs) ← arguments (ps.map (visitUsing w ns read numeric outer))
    let some t := product ts | failure
    unify a t
    return bs
  | ⟨_, .list ps⟩ => fun a => do
    let b ← fresh
    unify a (sequence b)
    return (← (ps.map (visitUsing w ns read numeric outer)).mapM (· b)).reverse.flatten
  | ⟨_, .cons h t⟩ => fun a => do
    let b ← fresh
    unify a (sequence b)
    let xs ← visitUsing w ns read numeric outer h b
    return (← visitUsing w ns read numeric outer t a) ++ xs
  | _ => fun _ => failure
termination_by sizeOf p

def visitWith (numeric : Bool) (outer : List String) (p : Surface.Pattern) : Visit n :=
  visitUsing w ns (queries R) numeric outer p

/-- Quantified proposals cannot defer an overloaded numeral or offset. -/
def visit (outer : List String) (p : Surface.Pattern) : Visit n :=
  visitWith R ns false outer p

def collect (outer : Bindings n) (start : Nat) :
    (rows : Expression.Rows) → Option (Table (ordinaryWorld w) ns n rows)
  | [] => some ⟨[], rfl, start⟩
  | row :: rows => do
    let (bs, st) ← visit R ns (outer.map Prod.fst) row.1 input {next := start}
    guard (bs.map Prod.fst).Nodup
    let u ← resolve? w ns (bs ++ outer) st.next row.2
    let rest ← collect outer u.generate.next rows
    return ⟨⟨row, st.equations, u⟩ :: rest.arms, congrArg (row :: ·) rest.original, rest.next⟩

/-- Traverse only surrounding parentheses or blocks. Never move a
constraint across an intervening value binder. -/
def cases? (e : Surface.Expr) : Option (Option Surface.Expr × Expression.Rows) :=
  match e with
  | ⟨_, .paren u⟩ | ⟨_, .block u⟩ => cases? u
  | ⟨_, .cases src rows⟩ => some (src, rows)
  | _ => none
termination_by sizeOf e

def Table.generalize {ns : Namespace} {rows : Expression.Rows}
    (t : Table w ns 0 rows) (extra : Equations 0) (a : TypeExpr 0) : Option Scheme := do
  let s ← t.solve extra
  guard (s.visible a)
  return Inference.Pattern.scheme (a.subst s.subst)

/-- Solve for curried parameters using the packed input shared by all rows.
Reserve one variable per parameter before visiting any arms. -/
def parameterType (l : Locals n) (arity : Nat) (rows : Expression.Rows) : Option (TypeExpr n) := do
  let ts : List (TypeExpr n) := (List.range arity).map fun i => .var (2 + i)
  let packed ← product ts
  let t ← collect R ns (l.map fun (x, a) => (x, encode rigid a)) (2 + arity) rows
  let s ← t.solve [(input, packed)]
  let a := ts.foldr arrow result
  guard (s.visible a)
  return a.subst s.subst

/-- A file-level lambda may quantify residual type variables. -/
def formals (R : @Resolver w.types obs _ w.runtime 0) (ns : Namespace)
    (params : List Surface.Pattern) (body : Surface.Expr) : Option Scheme := do
  let p :: qs := params | none
  guard (params.any (needsPattern ns))
  return Inference.Pattern.scheme (← parameterType R ns [] params.length [(Expression.params p qs, body)])

/-- Propose a closed scheme for a patterned lambda, match or function.
No lowering evidence is obtained from this pass. -/
def propose (R : @Resolver w.types obs _ w.runtime 0) (ns : Namespace) (rhs : Surface.Expr) :
    Option Scheme := do
  let (params, body) := match rhs.val with
    | .lambda ps e => (ps, e)
    | _ => ([], rhs)
  let some (src, rows) := cases? body | formals R ns params body
  guard (!rows.isEmpty)
  let ((ts, bs), st) ← arguments (params.map (visit R ns [])) {next := 2}
  guard (bs.map Prod.fst).Nodup
  let (tail, extra, next) ← match src with
    | none => pure (arrow input result, [], st.next)
    | some e => do
      let u ← resolve? w ns bs st.next e
      pure (result, u.atType input, u.generate.next)
  let t ← collect R ns bs next rows
  t.generalize (extra ++ st.equations) (ts.foldr arrow tail)

def known (a : TypeExpr n) : Option (Ty n) := do
  guard a.vars.isEmpty
  return Inference.Pattern.decode Ty.param (fun _ => .bool) a

/-- A polymorphic constructor in the scrutinee may leave a slot open
which is determined only in a later arm. Enclosing parameters stay rigid. -/
def inputHint (l : Locals n) (src : Surface.Expr) (rows : Expression.Rows) (hint : Option (Ty n)) :
    Option (Ty n) := do
  let bs := l.map fun (x, a) => (x, encode rigid a)
  let u ← resolve? w ns bs 2 src
  let t ← collect R ns bs u.generate.next rows
  let s ← t.solve (u.atType input ++ hint.toList.map fun b => (result, encode rigid b))
  known (input.subst s.subst)

/-- The typed input and later arms may determine an ambiguous first
body, such as an empty list or a polymorphic nullary constructor. -/
def resultHint (l : Locals n) (a : Ty n) (rows : Expression.Rows) : Option (Ty n) := do
  let bs := l.map fun (x, b) => (x, encode rigid b)
  let t ← collect R ns bs 2 rows
  let s ← t.solve [(input, encode rigid a)]
  known (result.subst s.subst)

end Silmaril.Logic.Lem.Pattern.Linker.Constraints
