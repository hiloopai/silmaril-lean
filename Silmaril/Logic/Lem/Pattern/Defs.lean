module

public import Silmaril.Logic.Lem.Core.Library.Defs
public import Silmaril.Logic.Lem.Pattern.Observation.Defs

/-!
# Typed Lem patterns and ordered clauses

Patterns decompose by conjunction on the same input and by a change of input.
The relation for a constructor uses its introduction form. A test and a total
selector implement the inverse only on the image of that constructor.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern

open Core

variable [TypeModel] [Observations]

variable {F G : Fragment} {n d : Nat} {a b r : Ty n} {Γ : Ctx n d}

/-- Link a library with its interpretation. No law follows just from a scheme. -/
structure Includes (M : Model F) (N : Model G) where
  hom : Hom G F
  agrees : M.reduct hom = N

variable {M : Model F}

abbrev Closed (F : Fragment) (a : Ty n) := Term F (Fin.elim0 : Ctx n 0) a

/-- The successful input/payload pairs, specified independently of the generated tests. -/
inductive Shape (F : Fragment) : Ty n → Ty n → Type where
  | ctor {a b : Ty n} (make : Closed F (.arr b a)) : Shape F a b
  | field {a b : Ty n} (get : Closed F (.arr a b)) : Shape F a b
  | literal {a : Ty n} (v : Closed F a) : Shape F a a
  | offset (k : Nat) : Shape F .nat .nat
  | nil (a : Ty n) : Shape F (.list a) (.list a)
  | cons (a : Ty n) : Shape F (.list a) (.prod a (.list a))

def Shape.rel (M : Model F) (δ : TyEnv n) :
    {a b : Ty n} → Shape F a b → Val δ a → Val δ b → Prop
  | _, _, .ctor make, x, y => x = make.value M δ y
  | _, _, .field get, x, y => get.value M δ x = y
  | _, _, .literal v, x, y => x = v.value M δ ∧ x = y
  | _, _, .offset k, x, y => x = Nat.add y k
  | _, _, .nil _, x, y => x = [] ∧ x = y
  | _, _, .cons _, x, y => x = y.1 :: y.2

/-- A conservative syntactic check. Constructor metadata is never coverage evidence. -/
def Shape.total : {a b : Ty n} → Shape F a b → Bool
  | _, _, .field _ | _, _, .offset 0 => true
  | _, _, _ => false

abbrev Op (F : Fragment) (a b : Ty n) :=
  ∀ {d : Nat} {Γ : Ctx n d}, Term F Γ a → Term F Γ b

/-- Optional evidence for a sufficient condition on the input. The payload's
observations must agree with the subtree at `path`. -/
structure Route (M : Model F) (shape : Shape F a b) where
  guard : Cube
  path : Path
  sound : ∀ (δ : TyEnv n) (x : Val δ a), guard.accepts (observe δ a x) →
    ∃ y, shape.rel M δ x y ∧ ∀ p, observe δ b y p = observe δ a x (path ++ p)

/-- Obligations are local to one primitive. A selector is unconstrained on a miss. -/
structure View (M : Model F) (shape : Shape F a b) where
  test : Op F a .bool
  select : Op F a b
  route? : Option (Route M shape) := none
  law : ∀ {d} {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) (u : Term F Γ a) (y : Val δ b),
    shape.rel M δ (u.eval M δ ρ) y ↔
      (test u).eval M δ ρ = true ∧ (select u).eval M δ ρ = y

abbrev View.shape {s : Shape F a b} (_ : View M s) := s

inductive Pat (M : Model F) : Ty n → Type where
  | wild {a : Ty n} : Pat M a
  | bind {a : Ty n} (name : String) : Pat M a
  | via {a b : Ty n} {s : Shape F a b} (v : View M s) (p : Pat M b) : Pat M a
  | both {a : Ty n} (p q : Pat M a) : Pat M a

/-- Lexical locals in nearest-first order. -/
abbrev Locals (n : Nat) := List (String × Ty n)

def Locals.ctx : (l : Locals n) → Ctx n l.length
  | [] => Fin.elim0
  | (_, a) :: l => (Locals.ctx l).push a

/-- Outer shadowing is allowed. An absent name cannot produce a local index. -/
def Locals.lookup (l : Locals n) (name : String) : Option (Fin l.length) :=
  l.findFinIdx? (fun entry => entry.1 == name)

namespace Pat

def scope : {a : Ty n} → Pat M a → Locals n → Locals n
  | _, .wild, l => l
  | a, .bind name, l => (name, a) :: l
  | _, .via _ p, l => p.scope l
  | _, .both p q, l => q.scope (p.scope l)

def Linear (p : Pat M a) : Prop := ((p.scope []).map Prod.fst).Nodup

instance (p : Pat M a) : Decidable p.Linear := inferInstanceAs (Decidable (List.Nodup _))

/-- The last binder introduced occupies index zero. Conjunction threads environments. -/
def Matches (δ : TyEnv n) : {a : Ty n} → (p : Pat M a) → Val δ a →
    (l : Locals n) → Env δ l.ctx → Env δ (p.scope l).ctx → Prop
  | _, .wild, _, _, ρ, σ => ρ = σ
  | _, .bind _, x, _, ρ, σ => ρ.push x = σ
  | _, .via v p, x, l, ρ, σ => ∃ y, v.shape.rel M δ x y ∧ p.Matches δ y l ρ σ
  | _, .both p q, x, l, ρ, σ =>
    ∃ τ, p.Matches δ x l ρ τ ∧ q.Matches δ x (p.scope l) τ σ

def irrefutable : {a : Ty n} → Pat M a → Bool
  | _, .wild | _, .bind _ => true
  | _, .via v p => v.shape.total && p.irrefutable
  | _, .both p q => p.irrefutable && q.irrefutable

/-- Abstract the pattern's binders in introduction order. -/
def arrows : {a : Ty n} → Pat M a → Ty n → Ty n
  | _, .wild, r => r
  | a, .bind _, r => .arr a r
  | _, .via _ p, r => p.arrows r
  | _, .both p q, r => p.arrows (q.arrows r)

def close : {a r : Ty n} → (p : Pat M a) → (l : Locals n) →
    Term F (p.scope l).ctx r → Term F l.ctx (p.arrows r)
  | _, _, .wild, _, body => body
  | _, _, .bind _, _, body => .lam body
  | _, _, .via _ p, l, body => p.close l body
  | _, _, .both p q, l, body => p.close l (q.close (p.scope l) body)

/-- All selectors run in the ambient context, outside the binders of the body. -/
def feed : {a r : Ty n} → (p : Pat M a) → Term F Γ a →
    Term F Γ (p.arrows r) → Term F Γ r
  | _, _, .wild, _, f => f
  | _, _, .bind _, u, f => .app f u
  | _, _, .via v p, u, f => p.feed (v.select u) f
  | _, _, .both p q, u, f => q.feed u (p.feed u f)

end Pat

def branch (D : Includes M Data.model) (t : Term F Γ .bool) (yes no : Term F Γ r) :
    Term F Γ r :=
  .app (.app (.app ((Data.cond r).map D.hom) t) yes) no

def Pat.test (D : Includes M Data.model) : {a : Ty n} → Pat M a → Term F Γ a → Term F Γ .bool
  | _, .wild, _ => .bool true
  | _, .bind _, _ => .bool true
  | _, .via v p, u => branch D (v.test u) (p.test D (v.select u)) (.bool false)
  | _, .both p q, u => branch D (p.test D u) (q.test D u) (.bool false)

/-- A right-hand side can see exactly its pattern binders and the outer context. -/
structure Clause (M : Model F) (l : Locals n) (a r : Ty n) where
  pat : Pat M a
  linear : pat.Linear
  body : Term F (pat.scope l).ctx r

variable {l : Locals n}

/-- The zero-based winning row and its value. A skip requires failure of the entire row. -/
inductive First (δ : TyEnv n) (ρ : Env δ l.ctx) (x : Val δ a) :
    List (Clause M l a r) → Nat → Val δ r → Prop where
  | hit {c cs σ} : c.pat.Matches δ x l ρ σ → First δ ρ x (c :: cs) 0 (c.body.eval M δ σ)
  | skip {c cs i y} : (¬ ∃ σ, c.pat.Matches δ x l ρ σ) →
      First δ ρ x cs i y → First δ ρ x (c :: cs) (i+1) y

/-- Coverage is a semantic property of every input, independently of fallback code. -/
def Covers (cs : List (Clause M l a r)) : Prop :=
  ∀ (δ : TyEnv n) (ρ : Env δ l.ctx) (x : Val δ a), ∃ i y, First δ ρ x cs i y

/-- Finds a single irrefutable row. A negative answer leaves coverage open. -/
def hasCatchAll (cs : List (Clause M l a r)) : Bool := cs.any fun c => c.pat.irrefutable

/-- Carry the success flag separately so failure never masquerades as a value. -/
structure Decision (F : Fragment) (Γ : Ctx n d) (r : Ty n) where
  defined : Term F Γ .bool
  value : Term F Γ r

def Decision.run (z : Decision F Γ r) (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) :
    Option (Val δ r) :=
  if (show Bool from z.defined.eval M δ ρ) then some (z.value.eval M δ ρ) else none

/-- Relocate abstracted bodies only. Tests and arguments are generated in the target context. -/
def compileWith (D : Includes M Data.model)
    (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b)
    (u : Term F Γ a) (fallback : Term F Γ r) :
    List (Clause M l a r) → Decision F Γ r
  | [] => ⟨.bool false, fallback⟩
  | c :: cs =>
    let rest := compileWith D lift u fallback cs
    let guard := c.pat.test D u
    ⟨branch D guard (.bool true) rest.defined,
      branch D guard (c.pat.feed u (lift (c.pat.close l c.body))) rest.value⟩

def compile (D : Includes M Data.model) (u : Term F l.ctx a) (fallback : Term F l.ctx r)
    (cs : List (Clause M l a r)) : Decision F l.ctx r :=
  compileWith D (fun t => t) u fallback cs

end Silmaril.Logic.Lem.Pattern
