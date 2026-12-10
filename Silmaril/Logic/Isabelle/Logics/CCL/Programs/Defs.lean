module

public import Mathlib.Order.FixedPoints
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Tactic.DeriveCountable

/-! # Closed CCL programs and weak-head observations -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.CCL

/-- A program context with three slots. Lambda and case bodies bind their own slots.
Captured variables may be packed in the environment as a nested pair. -/
inductive Body where
  | env | x | y
  | bit (b : Bool)
  | pair (a b : Body)
  | lam (body capture : Body)
  | app (f t : Body)
  | cases (t d e onPair onLam capture : Body)
  | subst (body capture arg₁ arg₂ : Body)
  deriving DecidableEq, Repr, Countable

/-- Programs of Isabelle sort `i`. A lambda carries code and a closed environment. -/
inductive Term where
  | bit (b : Bool)
  | pair (a b : Term)
  | lam (body : Body) (capture : Term)
  | app (f t : Term)
  | cases (t d e : Term) (onPair onLam : Body) (capture : Term)
  deriving DecidableEq, Repr, Countable

/-- Simultaneous, capture-free substitution. The code under a binder stays untouched. -/
def Body.run (e x y : Term) : Body → Term
  | .env => e
  | .x => x
  | .y => y
  | .bit b => .bit b
  | .pair a b => .pair (a.run e x y) (b.run e x y)
  | .lam b c => .lam b (c.run e x y)
  | .app f a => .app (f.run e x y) (a.run e x y)
  | .cases t d f p l c => .cases (t.run e x y) (d.run e x y) (f.run e x y) p l (c.run e x y)
  | .subst b c a a' => b.run (c.run e x y) (a.run e x y) (a'.run e x y)

def Term.tt := Term.bit true
def Term.ff := Term.bit false

/-- The two slots of a unary context refer to the same argument. -/
def Body.call (b : Body) (e x : Term) : Term := b.run e x x

def Body.delta := Body.lam (.app .x .x) (.bit true)
def Body.bot := Body.app Body.delta Body.delta

/-- Divergence is self-application, as in `bot_def`. -/
def Term.delta := Term.lam (.app .x .x) .tt
def Term.bot := Term.app Term.delta Term.delta

def Term.fix (b : Body) (e : Term) : Term :=
  let d := Term.lam (.subst b .env (.app .x .x) (.app .x .x)) e
  .app d d

def Term.applyDef (f x : Term) := Term.cases f .bot .bot .bot (.app .x .env) x

def Term.cond (b t u : Term) := Term.cases b t u .bot .bot .tt
def Term.split (t : Term) (f : Body) (e : Term) := Term.cases t .bot .bot f .bot e
def Term.fst (t : Term) := t.split .x .tt
def Term.snd (t : Term) := t.split .y .tt
def Term.inl (t : Term) := Term.pair .tt t
def Term.inr (t : Term) := Term.pair .ff t
def Term.zero := Term.inl .tt
def Term.succ := Term.inr

/-- A weak-head value retains *unevaluated* arguments and body. -/
inductive Value where
  | bit (b : Bool)
  | pair (a b : Term)
  | lam (body : Body) (capture : Term)
  deriving DecidableEq, Repr, Countable

def Value.term : Value → Term
  | .bit b => .bit b
  | .pair a b => .pair a b
  | .lam b e => .lam b e

/-- The lambda handler sees the reified function. Its body can be invoked by application. -/
def Value.select (d e : Term) (p l : Body) (c : Term) : Value → Term
  | .bit true => d
  | .bit false => e
  | .pair x y => p.run c x y
  | .lam b env => l.call c (.lam b env)

/-- Call-by-name evaluation to weak head normal form. -/
inductive Eval : Term → Value → Prop where
  | bit (b) : Eval (.bit b) (.bit b)
  | pair (x y) : Eval (.pair x y) (.pair x y)
  | lam (b c) : Eval (.lam b c) (.lam b c)
  | app {f x b c w} : Eval f (.lam b c) → Eval (b.call c x) w → Eval (.app f x) w
  | cases {t d e p l c v w} : Eval t v → Eval (v.select d e p l c) w →
      Eval (.cases t d e p l c) w

/-- The observable part of `SIM`, including the universal test on functions. -/
def Matches (R : Term → Term → Prop) : Value → Value → Prop
  | .bit b, .bit b' => b = b'
  | .pair x y, .pair x' y' => R x x' ∧ R y y'
  | .lam b c, .lam b' c' => ∀ x, R (b.call c x) (b'.call c' x)
  | _, _ => False

def Forward (R : Term → Term → Prop) (s t : Term) : Prop :=
  ∀ v, Eval s v → ∃ w, Eval t w ∧ Matches R v w

/-- Greatest simulation by the union-of-postfixed-relations definition in `Gfp.thy`. -/
def Below (s t : Term) : Prop :=
  ∃ R, (∀ x y, R x y → Forward R x y) ∧ R s t

/-- Independently quantified two-sided bisimulation. -/
def Equiv (s t : Term) : Prop :=
  ∃ R, (∀ x y, R x y → Forward R x y ∧ Forward (Function.swap R) y x) ∧ R s t

def Diverges (t : Term) := ∀ v, ¬ Eval t v

end Silmaril.Logic.Isabelle.Logics.CCL
