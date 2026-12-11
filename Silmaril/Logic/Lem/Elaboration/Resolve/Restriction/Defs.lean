module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Head

/-! # Type constraints for Lem quantifiers and set images -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

inductive Restriction where
  | list | set

namespace Restriction

def domain {n} : Restriction → Ty n → Ty n
  | .list => Ty.list
  | .set => Sugar.Sets.ty

/-- Both polarities require a Boolean predicate over the elements of
the domain. This type alone gives neither quantifier a meaning. -/
def scheme (k : Restriction) : Scheme :=
  ⟨1, .arr (k.domain (.param 0)) (.arr (.arr (.param 0) .bool) .bool)⟩

/-- The domain sees the old scope. Only the predicate gains a local. -/
def hint {F : Fragment} {d} (k : Restriction) (c : F.Const k.scheme)
    (xs : Inference.Expr F d) (p : Inference.Expr F (d+1)) : Inference.Expr F d :=
  .app (.app (.global c) xs) (.lam p)

/-- Only simple unannotated variables introduce fresh unknowns.
Constructor patterns and type annotations require other checks. -/
def read (ns : Namespace) (b : Surface.Binder Surface.Expr) :
    Option (Restriction × Surface.Name × Surface.Expr) := do
  let (k, pat, xs) ← match b with
    | .name _ => none
    | .list p xs => some (Restriction.list, p, xs)
    | .set p xs => do
      guard (ns.typeAt ["set"] = some Sugar.Sets.head)
      pure (Restriction.set, p, xs)
  let (x, none) ← simple pat | none
  guard (ns.constructorAt [x.val]).isNone
  return (k, x, xs)

namespace PairImage

/-- A generator extends the lexical scope with the two components of
one pair. Its continuation and result have the same set type. -/
def scheme : Scheme :=
  let a := Ty.param (0 : Fin 3)
  let b := Ty.param (1 : Fin 3)
  let s := Sugar.Sets.ty (Ty.param (2 : Fin 3))
  ⟨3, .arr (Sugar.Sets.ty (.prod a b)) (.arr (.arr a (.arr b s)) s)⟩

def result : Scheme :=
  ⟨1, .arr .bool (.arr (.param 0) (Sugar.Sets.ty (.param 0)))⟩

/-- A single local need not have a product type. -/
def single : Scheme :=
  let a := Ty.param (0 : Fin 2)
  let s := Sugar.Sets.ty (Ty.param (1 : Fin 2))
  ⟨2, .arr (Sugar.Sets.ty a) (.arr (.arr a s) s)⟩

/-- Reuse homogeneous list inference for a possibly empty set display. -/
def display : Scheme :=
  ⟨1, .arr (.list (.param 0)) (Sugar.Sets.ty (.param 0))⟩

/-- Constraint for a callback taking a single pair argument. -/
def callback : Scheme :=
  let a := Ty.param (0 : Fin 3)
  let b := Ty.param (1 : Fin 3)
  let c := Ty.param (2 : Fin 3)
  ⟨3, .arr (.arr a (.arr b c)) (.arr (.prod a b) c)⟩

/-- An unrestricted name may have any element type. -/
def universal : Scheme := ⟨1, Sugar.Sets.ty (.param 0)⟩

/-- These symbols are constraints in the inference fragment only. -/
structure Ops (F : Fragment) where
  bind : F.Const scheme
  finish : F.Const result
  bindOne : F.Const single
  ofList : F.Const display
  members : F.Const display
  univ : F.Const universal
  uncurry : F.Const callback

def pairNames (ns : Namespace) (p : Surface.Pattern) : Option (String × String) := do
  let .tuple [a, b] := p.val | none
  let (x, none) ← simple a | none
  let (y, none) ← simple b | none
  guard (x.val != y.val && (ns.constructorAt [x.val]).isNone && (ns.constructorAt [y.val]).isNone)
  return (x.val, y.val)

inductive Input where
  | full
  | set (xs : Surface.Expr)
  | list (xs : Surface.Expr)

inductive Generator where
  | mk (first second : String) (domain : Input)
  | name (x : String) (domain : Input)

def Generator.domain? : Generator → Option Surface.Expr
  | .mk _ _ r | .name _ r =>
    match r with
    | .set xs | .list xs => some xs
    | .full => none

def Generator.names : Generator → List String
  | .mk x y _ => [x, y]
  | .name x _ => [x]

/-- Read the binders after closing implicit names in the surrounding
scope. A generator may shadow an outer local but cannot repeat a name
introduced by another generator of the same image. -/
def read (ns : Namespace) (bs : List (Surface.Binder Surface.Expr)) : Option (List Generator) := do
  guard (ns.typeAt ["set"] == some Sugar.Sets.head)
  let restricted := fun b p input => do
    if let some (x, y) := pairNames ns p then
      return Generator.mk x y input
    let (_, x, _) ← Restriction.read ns b
    return Generator.name x.val input
  let gs ← bs.mapM fun b => match b with
    | .name x => some (Generator.name x.val .full)
    | .set p xs => restricted b p (.set xs)
    | .list p xs => restricted b p (.list xs)
  guard (gs.flatMap Generator.names).Nodup
  return gs

abbrev Child (F : Fragment) := (ls : List String) → Surface.Expr → Option (Inference.Expr F ls.length)

/-- Reuse the set generator types for MEM and unrestricted names.
The class adapter gives both input symbols plain schemes. -/
def Input.tree {F : Fragment} (op : Ops F) (child : Child F) (ls : List String) :
    Input → Option (Inference.Expr F ls.length)
  | .full => some (.global op.univ)
  | .set xs => child ls xs
  | .list xs => (child ls xs).map (.app (.global op.members))

/-- A domain sees only the outer scope and earlier generators. The
predicate and the projection see every binding, newest first. -/
def tree {F : Fragment} (op : Ops F) (child : Child F) (pred elem : Surface.Expr)
    (ls : List String) : List Generator → Option (Inference.Expr F ls.length)
  | [] => do
    return .app (.app (.global op.finish) (← child ls pred)) (← child ls elem)
  | .name x domain :: gs => do
    let xs ← domain.tree op child ls
    let body ← tree op child pred elem (x :: ls) gs
    return .app (.app (.global op.bindOne) xs) (.lam body)
  | .mk x y domain :: gs => do
    let xs ← domain.tree op child ls
    let body ← tree op child pred elem (y :: x :: ls) gs
    return .app (.app (.global op.bind) xs) (.lam (.lam body))

/-- A reconstruction of the inference syntax of a child at a fixed type. -/
abbrev Reconstructs {F : Fragment} {d n} (Γ : Ctx n d)
    (r : Option (Inference.Expr F d)) (a : Ty n) : Prop :=
  ∃ l, r = some (Inference.forget l) ∧ HasType F Γ l a

/-- Check the actual input at its source collection type. -/
def Input.Admits {F : Fragment} {n} (child : Child F) (ls : List String) (Γ : Ctx n ls.length)
    (a : Ty n) : Input → Prop
  | .full => True
  | .set xs => Reconstructs Γ (child ls xs) (Sugar.Sets.ty a)
  | .list xs => Reconstructs Γ (child ls xs) (.list a)

/-- Independent typing of an ordered sequence of generators. The
predicate is Boolean, and the element determines the output type. -/
inductive Typing {F : Fragment} {n} (child : Child F) (pred elem : Surface.Expr) :
    (ls : List String) → Ctx n ls.length → List Generator → Ty n → Prop where
  | done {ls Γ v} :
      Reconstructs Γ (child ls pred) .bool → Reconstructs Γ (child ls elem) v →
      Typing child pred elem ls Γ [] (Sugar.Sets.ty v)
  | one {ls Γ x domain gs a v} :
      Input.Admits child ls Γ a domain →
      Typing child pred elem (x :: ls) (Γ.push a) gs (Sugar.Sets.ty v) →
      Typing child pred elem ls Γ (.name x domain :: gs) (Sugar.Sets.ty v)
  | step {ls Γ x y domain gs a b v} :
      Input.Admits child ls Γ (.prod a b) domain →
      Typing child pred elem (y :: x :: ls) ((Γ.push a).push b) gs (Sugar.Sets.ty v) →
      Typing child pred elem ls Γ (.mk x y domain :: gs) (Sugar.Sets.ty v)

end PairImage

namespace GuardedImage

def binder (ns : Namespace) (p : Surface.Pattern) : Option String := do
  let (x, none) ← simple p | none
  guard (ns.constructorAt [x.val]).isNone
  return x.val

def refers (x : String) (e : Surface.Expr) : Bool :=
  match e.val with
  | .ident p => components p == [x]
  | _ => false

def applies (f x : String) (e : Surface.Expr) : Bool :=
  match e.val with
  | .app g a => refers f g && refers x a
  | _ => false

/-- A guarded payload image of a unary constructor. Parameter zero
is the projected payload, parameter one the independent input. -/
def scheme (tagged : Ty 1) : Scheme :=
  let out : Ty 2 := .param 0
  let src : Ty 2 := .param 1
  ⟨2, (src.arr (tagged.subst fun _ => out)).arr ((Sugar.Sets.ty src).arr (Sugar.Sets.ty out))⟩

/-- Infer the callback codomain from the two installed constructors.
The guard and projection must inspect the same local application. This
only proposes a type. The pattern policy still checks both matches. -/
def codomain? (w : World) (ns : Namespace) (ps : List Surface.Pattern) (body : Surface.Expr) :
    Option (Ty 1) := do
  let .comprehension false elem [b] pred := body.val | none
  let .cases (some project) [(pat, val)] := elem.val | none
  let .cases (some check) [(hit, ⟨_, .lit (.bool true)⟩), (miss, ⟨_, .lit (.bool false)⟩)] := pred.val | none
  let [fn, input] := ps | none
  let f ← binder ns fn
  let xs ← binder ns input
  let (.set, x, domain) ← read ns b | none
  guard (f != xs && f != x.val && refers xs domain && applies f x.val project && applies f x.val check)
  let .app ctor [v] := pat.val | none
  guard (refers (← binder ns v) val)
  let .app yes [⟨_, .wild⟩] := hit.val | none
  let .app no [] := miss.val | none
  let k ← ns.constructorAt (components ctor)
  guard (ns.constructorAt (components yes) == some k)
  let j ← ns.constructorAt (components no)
  let ⟨1, .arr (.param _) t⟩ := (← w.lookup k).1 | none
  guard ((← w.lookup j).1 = ⟨1, t⟩)
  return t

end GuardedImage
end Restriction
end Silmaril.Logic.Lem.Elaboration
