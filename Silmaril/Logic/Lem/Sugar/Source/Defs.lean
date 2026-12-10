module

public import Silmaril.Logic.Lem.Sugar.Defs
public import Silmaril.Logic.Lem.Sugar.Source.Names
public import Silmaril.Logic.Lem.Sugar.Source.Monad
public import Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # Source rules for higher Lem expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source
open Core Pattern

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat}

abbrev Binder := Surface.Binder Surface.Expr

/-- The surrounding elaborator supplies the judgment for immediate children. -/
abbrev Child (F : Fragment) (n : Nat) :=
  (l : Locals n) → Surface.Expr → (a : Ty n) → Term F l.ctx a → Prop

structure Config (M : Model F) (n : Nat) where
  ns : Elaboration.Namespace
  patterns : Resolver M n
  lists : Includes M Lists.model
  sets : Sets.Representation M := .predicate
  full? : Option (Full M) := none
  monad? : Surface.Path → Option (MonadInfo F) := fun _ => none
  arbitrary? : Option (F.Const arbitraryScheme) := none

def Config.library (R : Config M n) : Library M := ⟨R.patterns.data, R.lists⟩

inductive BoolCall where
  | neg (arg : Surface.Expr)
  | binary (op : Connective) (left right : Surface.Expr)

def connective? : Elaboration.Key → Option Connective
  | ["Bool", "&&"] => some .conj
  | ["Bool", "||"] => some .disj
  | ["Bool", "-->"] => some .imp
  | ["Bool", "<->"] => some .equiv
  | ["Bool", "xor"] => some .xor
  | _ => none

/-- The hook specializes saturated calls to the standard Bool declarations.
Locally bound functions and other modules' operators go to ordinary application. -/
def boolCall? (ns : Elaboration.Namespace) (l : Locals n) (src : Surface.ExprNode) :
    Option BoolCall := do
  let key := fun (p : Surface.Path) => do
    guard (l.lookup p.root.val).isNone
    return (← (ns.resolve p.root.span (Elaboration.components p)).toOption).val
  match src with
  | .app ⟨_, .ident p⟩ x =>
    guard ((← key p) == ["Bool", "not"])
    return .neg x
  | .app ⟨_, .app ⟨_, .ident p⟩ x⟩ y => return .binary (← connective? (← key p)) x y
  | .binop x op y => return .binary (← connective? (← key ⟨op, []⟩)) x y
  | _ => none

variable (R : Config M n) (C : Child F n)

/-- Only grouping and matching type ascriptions may surround the enumerated
set. This rule cannot turn an arbitrary predicate into a finite domain. -/
inductive SetDisplay (a : Ty n) (es : List Surface.Expr) : Surface.Expr → Prop where
  | literal {s} : SetDisplay a es ⟨s, .set es⟩
  | paren {s e} : SetDisplay a es e → SetDisplay a es ⟨s, .paren e⟩
  | block {s e} : SetDisplay a es e → SetDisplay a es ⟨s, .block e⟩
  | typed {s e ty} : R.patterns.annotation? ty = some (R.sets.type a) →
      SetDisplay a es e → SetDisplay a es ⟨s, .typed e ty⟩

/-- Membership restrictions are checked before pattern scope extension. -/
inductive Range (l : Locals n) : Binder → {a : Ty n} → Domain M l.ctx a → Pat M a → Prop where
  | name {x a Q} : Range l (.name x) (a := a) (.unbounded Q) (.bind x.val)
  | list {src e a xs p hp} : C l e (.list a) xs → R.patterns.resolve l src a = .ok ⟨p, hp⟩ →
      Range l (.list src e) (.list xs) p
  | set {src e a Q s p hp} : C l e (R.sets.type a) s → R.patterns.resolve l src a = .ok ⟨p, hp⟩ →
      Range l (.set src e) (.set Q (R.sets.unpack s)) p
  | finite {src e a es ts p hp} : SetDisplay R a es e →
      List.Forall₂ (fun x t => C l x a t) es ts → R.patterns.resolve l src a = .ok ⟨p, hp⟩ →
      Range l (.set src e) (.finite ts) p

inductive Query : Ty n → Type where
  | quant (u : Bool) (body : Surface.Expr) : Query .bool
  | list (a : Ty n) (elem pred : Surface.Expr) : Query (.list a)
  | set (a : Ty n) (elem pred : Surface.Expr) : Query (setTy a)

def introduced {a : Ty n} (p : Pat M a) (seen : List String) :=
  (p.scope []).map Prod.fst ++ seen

/-- Names may shadow outer locals but cannot repeat in one quantifier or comprehension. -/
inductive QueryOf : (l : Locals n) → List String → List Binder →
    {b : Ty n} → Query b → Expr M l b → Prop where
  | test {l seen u body t} : C l body .bool t → QueryOf l seen [] (.quant u body) (.core t)
  | list {l seen a e g t v} : C l e a t → C l g .bool v →
      QueryOf l seen [] (.list a e g) (.guard v (.list [t]) (.list []))
  | set {l seen a e g t v Q} : C l e a t → C l g .bool v →
      QueryOf l seen [] (.set a e g) (.guard v (.set Q [t]) (.set Q []))
  | quant {l seen src bs a dom p u body rest} :
      Range R C l src (a := a) dom p → (introduced p seen).Nodup →
      QueryOf (p.scope l) (introduced p seen) bs (.quant u body) rest →
      QueryOf l seen (src :: bs) (.quant u body) (.quant u dom p rest)
  | collect {l seen src bs a xs p b e g rest} :
      Range R C l src (a := a) (.list xs) p → (introduced p seen).Nodup →
      QueryOf (p.scope l) (introduced p seen) bs (.list b e g) rest →
      QueryOf l seen (src :: bs) (.list b e g) (.collect xs p rest)
  | image {l seen src bs a dom p b e g rest} :
      Range R C l src (a := a) dom p → (introduced p seen).Nodup →
      QueryOf (p.scope l) (introduced p seen) bs (.set b e g) rest →
      QueryOf l seen (src :: bs) (.set b e g) (.image dom p rest)

/-- Each do line has a fresh pattern environment. Later lines may shadow it. -/
inductive DoOf (m : MonadInfo F) (b : Ty n) (result : Surface.Expr) :
    (l : Locals n) → List (Surface.Pattern × Surface.Expr) → Expr M l (applyT m.t b) → Prop where
  | done {l t} : C l result (applyT m.t b) t → DoOf m b result l [] (.core t)
  | bind {l src e bs a action p hp total rest} :
      C l e (applyT m.t a) action → R.patterns.resolve l src a = .ok ⟨p, hp⟩ →
      DoOf m b result (p.scope l) bs rest →
      DoOf m b result l ((src, e) :: bs) (.bind (m.op a b) action p total rest)
  | bindCase {l src e bs a action p hp miss rest} :
      C l e (applyT m.t a) action → R.patterns.resolve l src a = .ok ⟨p, hp⟩ →
      R.arbitrary? = some miss → DoOf m b result (p.scope l) bs rest →
      DoOf m b result l ((src, e) :: bs) (.bindCase (m.op a b) action p miss rest)

/-- Source correspondence at the boundary of one higher expression. -/
inductive From (l : Locals n) : Surface.ExprNode → {a : Ty n} → Expr M l a → Prop where
  | neg {src e t} : boolCall? R.ns l src = some (.neg e) → C l e .bool t → From l src (.neg t)
  | binary {src op x y p q} : boolCall? R.ns l src = some (.binary op x y) →
      C l x .bool p → C l y .bool q → From l src (.binary op p q)
  | list {es a ts} : List.Forall₂ (fun e t => C l e a t) es ts → From l (.list es) (.list ts)
  | empty {a} : From l (.set []) (R.sets.pack (.empty a))
  | set {es a ts Q} : List.Forall₂ (fun e t => C l e a t) es ts →
      From l (.set es) (R.sets.pack (.set Q ts))
  | quant {u bs body t} : bs ≠ [] → QueryOf R C l [] bs (.quant u body) t →
      From l (.quant u bs body) t
  | collect {e bs g b t} : bs ≠ [] → QueryOf R C l [] bs (.list b e g) t →
      From l (.comprehension true e bs g) t
  | image {e bs g b t} :
      QueryOf R C l [] (setBinders R.ns (l.map Prod.fst) e bs) (.set b e g) t →
      From l (.comprehension false e bs g) (R.sets.pack t)
  | action {path bs result m b t} : R.monad? path = some m → DoOf R C m b result l bs t →
      From l (.doBlock path bs result) t

abbrev Checked (l : Locals n) (src : Surface.ExprNode) (a : Ty n) :=
  {e : Expr M l a // From R C l src e}

end Silmaril.Logic.Lem.Sugar.Source
