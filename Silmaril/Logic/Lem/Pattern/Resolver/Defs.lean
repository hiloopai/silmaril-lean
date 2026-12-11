module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs
public import Silmaril.Logic.Lem.Pattern.Number.Defs
public import Silmaril.Logic.Lem.Pattern.Vector.Defs

/-! # Checking parsed patterns at a resolved Core type -/

public section

namespace Silmaril.Logic.Lem.Pattern

open Core

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat}

abbrev Result := Except Surface.Diagnostic

/-- Look up the declaration before specialization, so a type error cannot create a binder. -/
structure Head (M : Model F) (n : Nat) where
  arity : Nat
  instantiate : (t : Ty n) → Option (Constructor M t)

structure Member (M : Model F) (t : Ty n) where
  /-- Canonical field identity after resolving module aliases. -/
  key : List String
  type : Ty n
  field : Field M t type

/-- An introduction term with a certified inverse, for carriers such as Num.natural. -/
abbrev Shift (M : Model F) (a : Ty n) := Σ make : Closed F (.arr a a), View M (.ctor make)

/-- The caller supplies the name table and specializes overloaded operations. -/
structure Resolver (M : Model F) (n : Nat) where
  data : Includes M Data.model
  primitives : Includes M Primitives.model
  head? : Surface.Path → Option (Head M n) := fun _ => none
  member? : Surface.Path → (t : Ty n) → Option (Member M t) := fun _ _ => none
  annotation? : Surface.Ty → Option (Ty n) := fun _ => none
  /-- Check a partial annotation only when the caller has determined the input type. -/
  partialAnnotation : Surface.Ty → Ty n → Bool := fun _ _ => false
  constant? : Surface.Literal → (t : Ty n) → Option (Constant M t) := fun _ _ => none
  offset? : Nat → (t : Ty n) → Option (Shift M t) := fun _ _ => none
  vector? : (t : Ty n) → Option (VectorInfo M t) := fun _ => none
  width? : Surface.Pattern → Option Nat := fun _ => none
  /-- Consulted only if neither the builtin nat nor a supplied inverse applies. -/
  number? : Nat → (t : Ty n) → Option (Number.Offset M t) := fun _ _ => none

namespace Resolver

variable (R : Resolver M n)

/-- A partial annotation cannot override a fully formed type. -/
@[expose] def annotationAt? (ty : Surface.Ty) (a : Ty n) : Option (Ty n) :=
  R.annotation? ty <|> if R.partialAnnotation ty a then some a else none

private abbrev Check (M : Model F) (n : Nat) := (t : Ty n) → Result (Pat M t)

private def fail {α : Type} (span : Surface.Span) (msg : String) : Result α :=
  .error ⟨span, msg⟩

private def literal (span : Surface.Span) (v : Surface.Literal) : Check M n
  | .bool => match v with
    | .bool b => .ok (Constant.bool R.primitives b).pat
    | _ => fail span "expected a Boolean literal"
  | .nat => match v with
    | .num _ k => .ok (Constant.nat R.data R.primitives k).pat
    | _ => fail span "expected a natural numeral"
  | t => match R.constant? v t with
    | some c => .ok c.pat
    | none => fail span "unresolved pattern literal"

private def tuple (span : Surface.Span) : List (Check M n) → Check M n
  | [p], t => p t
  | p :: q :: ps, .prod a b => do
    return .pair R.data (← p a) (← tuple span (q :: ps) b)
  | _, _ => fail span "expected a product matching the argument list"

private def application (l : Locals n) (id : Surface.Path) (args : List (Check M n))
    (t : Ty n) : Result (Pat M t) := do
  let bare := id.rest.isEmpty
  let shadowed := bare && (l.lookup id.root.val).isSome
  let head := if shadowed then none else R.head? id
  if let some h := head then
    if h.arity == args.length then
      let some c := h.instantiate t | fail id.root.span "constructor type mismatch"
      if c.arity != h.arity then fail id.root.span "inconsistent constructor profile"
      match c with
      | .constant v => return v.pat
      | .applied _ payload _ view => return .via view (← R.tuple id.root.span args payload)
    if !args.isEmpty then fail id.root.span "constructor arity mismatch"
  if bare && args.isEmpty then return .bind id.root.val
  fail id.root.span "expected a constructor"

private def record (t : Ty n) (seen : List (List String)) :
    List (Surface.Path × Check M n) → Result (Pat M t)
  | [] => .ok .wild
  | (id, check) :: fs => do
    let some f := R.member? id t | fail id.root.span "unknown field for this type"
    if f.key ∈ seen then fail id.root.span "duplicate record field"
    let p ← check f.type
    return .both (.via f.field.view p) (← record t (f.key :: seen) fs)

private def vector (span : Surface.Span) (ps : List (Check M n)) (t : Ty n) :
    Result (Pat M t) := do
  let some ⟨v, k, eq⟩ := R.vector? t | fail span "expected a sized vector"
  let items ← ps.mapM fun p => p v.elem
  if h : items.length = k then
    return eq ▸ v.elements (fun i => items.get (i.cast h.symm))
  else fail span "vector length mismatch"

private def knownWidth (p : Surface.Pattern) : Option Nat :=
  match p with
  | ⟨_, .vector ps⟩ => some ps.length
  | ⟨_, .typed _ ty⟩ => do return (← R.vector? (← R.annotation? ty)).width
  | ⟨_, .paren q⟩ | ⟨_, .alias q _⟩ => knownWidth q
  | _ => R.width? p
termination_by sizeOf p

private def segments (span : Surface.Span) (v : VectorFamily M n) (k start : Nat) :
    List (Option Nat × Check M n) → Result (Pat M (v.ty k))
  | [] => if start = k then .ok .wild else fail span "vector segments do not fill the input"
  | (w, check) :: ps => do
    let width ← match w with
      | some width => pure width
      | none =>
        match ps.mapM Prod.fst with
        | some ws => pure (k - start - ws.sum)
        | none => fail span "ambiguous vector segment widths"
    if fits : start + width ≤ k then
      let p ← check (v.ty width)
      let q ← segments span v k (start + width) ps
      return .both (v.segment start width fits p) q
    else fail span "vector segment outside the input"

private def unparenType : Surface.Ty → Surface.TypeNode
  | ⟨_, .paren t⟩ => unparenType t
  | t => t.val
termination_by t => sizeOf t

/-- Compare only groups explicitly present on both sides. Core cannot
distinguish a triple from a pair whose second component is a pair. -/
def agreesOnTuples (p : Surface.Pattern) (ty : Surface.Ty) : Bool :=
  match p with
  | ⟨_, .alias q _⟩ | ⟨_, .typed q _⟩ | ⟨_, .paren q⟩ => agreesOnTuples q ty
  | ⟨_, .tuple ps⟩ =>
    match unparenType ty with
    | .tuple ts => ps.length == ts.length &&
        ((ps.map agreesOnTuples).zipWith (· ·) ts).all id
    | _ => true
  | _ => true
termination_by sizeOf p

private def check (l : Locals n) (src : Surface.Pattern) (t : Ty n) : Result (Pat M t) :=
  match src with
  | ⟨_, .wild⟩ => .ok .wild
  | ⟨_, .paren p⟩ => check l p t
  | ⟨_, .typed p ty⟩ =>
    if !agreesOnTuples p ty then fail ty.span "pattern tuple arity mismatch"
    else if R.annotationAt? ty t = some t then check l p t else fail ty.span "pattern annotation mismatch"
  | ⟨_, .alias p name⟩ => do return (← check l p t).alias name.val
  | ⟨s, .lit v⟩ => R.literal s v t
  | ⟨s, .add name k⟩ => match t with
    | .nat => .ok (.via (View.offset R.primitives k) (.bind name.val))
    | a => match R.offset? k a with
      | some ⟨_, v⟩ => .ok (.via v (.bind name.val))
      | none => match R.number? k a with
        | some o => .ok (if k = 0 then .bind name.val else o.pat R.primitives name.val)
        | none => fail s "unresolved numeric offset"
  | ⟨_, .app id args⟩ => R.application l id (args.map fun p => check l p) t
  | ⟨s, .tuple ps⟩ => R.tuple s (ps.map fun p => check l p) t
  | ⟨_, .record fields⟩ => R.record t [] (fields.map fun f => (f.1, check l f.2))
  | ⟨s, .cons h tl⟩ => match t with
    | .list a => do return .cons R.data R.primitives (← check l h a) (← check l tl (.list a))
    | _ => fail s "cons requires a list"
  | ⟨s, .list ps⟩ => match t with
    | .list a => do return .sequence R.data R.primitives (← ps.mapM fun p => check l p a)
    | _ => fail s "expected a list"
  | ⟨s, .vector ps⟩ => R.vector s (ps.map fun p => check l p) t
  | ⟨s, .vectorConcat ps⟩ => do
    let some ⟨v, k, eq⟩ := R.vector? t | fail s "expected a sized vector"
    let parts := ps.map fun p => (R.knownWidth p, check l p)
    let q ← segments s v k 0 parts
    return eq ▸ q
termination_by sizeOf src
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fields›; cases f; simp_all; omega

def resolve (l : Locals n) (src : Surface.Pattern) (t : Ty n) :
    Result {p : Pat M t // p.Linear} := do
  let p ← R.check l src t
  if h : p.Linear then return ⟨p, h⟩ else fail src.span "duplicate pattern binding"

/-- Each written field contributes its canonical key and a typed
projection, in source order. Children all see the original scope. -/
inductive RecordFields (l : Locals n) (a : Ty n) :
    List (Surface.Path × Surface.Pattern) → List (List String) → Pat M a → Prop where
  | nil : RecordFields l a [] [] .wild
  | cons {id src fs keys rest} {f : Member M a} {p : {v : Pat M f.type // v.Linear}} :
      R.member? id a = some f → R.resolve l src f.type = .ok p →
      RecordFields l a fs keys rest →
      RecordFields l a ((id, src) :: fs) (f.key :: keys) (.both (.via f.field.view p.val) rest)

abbrev Body (F : Fragment) (r : Ty n) :=
  (scope : Locals n) → Surface.Expr → Result (Term F scope.ctx r)

/-- Pass the body to the client's expression elaborator in its own extended scope. -/
@[expose] def arm (l : Locals n) (a r : Ty n) (body : Body F r)
    (row : Surface.Pattern × Surface.Expr) : Result (Clause M l a r) := do
  let ⟨p, hp⟩ ← R.resolve l row.1 a
  return ⟨p, hp, ← body (p.scope l) row.2⟩

/-- A body checker may use the original pattern of this row. In particular
it need not identify rows by source span or by binder spelling. -/
@[expose] def armsWith (l : Locals n) (a r : Ty n) (body : Surface.Pattern → Body F r)
    (rows : List (Surface.Pattern × Surface.Expr)) : Result (List (Clause M l a r)) :=
  rows.mapM fun row => R.arm l a r (body row.1) row

@[expose] def arms (l : Locals n) (a r : Ty n) (body : Body F r)
    (rows : List (Surface.Pattern × Surface.Expr)) : Result (List (Clause M l a r)) :=
  R.armsWith l a r (fun _ => body) rows

end Resolver

end Silmaril.Logic.Lem.Pattern
