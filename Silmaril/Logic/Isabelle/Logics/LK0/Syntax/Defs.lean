module

public import Silmaril.Logic.Isabelle.Logics.LK0.Thms
public import Silmaril.Logic.Consequence.FirstOrder.Syntax.Thms
public import Silmaril.Logic.Isabelle.Logics.FOL.Defs
public import Mathlib.Logic.Equiv.List

/-!
# Single-sorted LK0 with definite descriptions

The variable convention and arity-indexed structures are those of native UFOL.
Terms and formulas are mutually recursive because `THE` binds a formula in a term.
All three binders bind variable zero.
-/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

open Institution.Examples

abbrev signature := FOL.signature
abbrev Model := UFOL.Structure signature

/-- The value outside the uniquely inhabited predicates is unspecified by LK0.
The fallback is a function of the extension of the predicate. -/
structure DescriptionModel where
  base : Model
  fallback : (base.carrier → Prop) → base.carrier

noncomputable def DescriptionModel.fixed (M : Model) : DescriptionModel :=
  ⟨M, fun _ => Classical.choice M.nonempty⟩

noncomputable def DescriptionModel.select (M : DescriptionModel) (p : M.base.carrier → Prop) :
    M.base.carrier :=
  by classical exact if h : ∃! x, p x then h.choose else M.fallback p

inductive Kind where
  | term | form

inductive Expr : Kind → ℕ → Type where
  | var {k} (i : Fin k) : Expr .term k
  | app {k n} (s : ℕ) (args : Fin n → Expr .term k) : Expr .term k
  | the {k} (p : Expr .form (k + 1)) : Expr .term k
  | eq {k} (a b : Expr .term k) : Expr .form k
  | rel {k n} (s : ℕ) (args : Fin n → Expr .term k) : Expr .form k
  | bot {k} : Expr .form k
  | neg {k} (p : Expr .form k) : Expr .form k
  | conj {k} (p q : Expr .form k) : Expr .form k
  | disj {k} (p q : Expr .form k) : Expr .form k
  | imp {k} (p q : Expr .form k) : Expr .form k
  | all {k} (p : Expr .form (k + 1)) : Expr .form k
  | ex {k} (p : Expr .form (k + 1)) : Expr .form k

abbrev Term := Expr .term
abbrev Formula := Expr .form

def ops (k : ℕ) : Ops (Formula k) := ⟨.bot, .neg, .conj, .disj, .imp⟩

namespace Expr

variable {t : Kind} {k m : ℕ}

/-- Structural Gödel numbering. The arity is part of each symbol. -/
def number : {t : Kind} → {k : ℕ} → Expr t k → ℕ
  | _, _, .var i => Nat.pair 0 i
  | _, _, .app (n := n) s args =>
      Nat.pair 1 (Nat.pair n (Nat.pair s (Encodable.encode (List.ofFn fun i => (args i).number))))
  | _, _, .the p => Nat.pair 2 p.number
  | _, _, .eq a b => Nat.pair 3 (Nat.pair a.number b.number)
  | _, _, .rel (n := n) s args =>
      Nat.pair 4 (Nat.pair n (Nat.pair s (Encodable.encode (List.ofFn fun i => (args i).number))))
  | _, _, .bot => Nat.pair 5 0
  | _, _, .neg p => Nat.pair 6 p.number
  | _, _, .conj p q => Nat.pair 7 (Nat.pair p.number q.number)
  | _, _, .disj p q => Nat.pair 8 (Nat.pair p.number q.number)
  | _, _, .imp p q => Nat.pair 9 (Nat.pair p.number q.number)
  | _, _, .all p => Nat.pair 10 p.number
  | _, _, .ex p => Nat.pair 11 p.number

def rename : {t : Kind} → {k m : ℕ} → (Fin k → Fin m) → Expr t k → Expr t m
  | _, _, _, σ, .var i => .var (σ i)
  | _, _, _, σ, .app s args => .app s fun i => (args i).rename σ
  | _, _, _, σ, .the p => .the (p.rename (UFOL.liftRename σ))
  | _, _, _, σ, .eq a b => .eq (a.rename σ) (b.rename σ)
  | _, _, _, σ, .rel s args => .rel s fun i => (args i).rename σ
  | _, _, _, _, .bot => .bot
  | _, _, _, σ, .neg p => .neg (p.rename σ)
  | _, _, _, σ, .conj p q => .conj (p.rename σ) (q.rename σ)
  | _, _, _, σ, .disj p q => .disj (p.rename σ) (q.rename σ)
  | _, _, _, σ, .imp p q => .imp (p.rename σ) (q.rename σ)
  | _, _, _, σ, .all p => .all (p.rename (UFOL.liftRename σ))
  | _, _, _, σ, .ex p => .ex (p.rename (UFOL.liftRename σ))

abbrev shift (e : Expr t k) := e.rename Fin.succ

def lift (σ : Fin k → Term m) : Fin (k + 1) → Term (m + 1) :=
  Fin.cases (.var 0) fun i => (σ i).shift

def subst : {t : Kind} → {k m : ℕ} → (Fin k → Term m) → Expr t k → Expr t m
  | _, _, _, σ, .var i => σ i
  | _, _, _, σ, .app s args => .app s fun i => (args i).subst σ
  | _, _, _, σ, .the p => .the (p.subst (lift σ))
  | _, _, _, σ, .eq a b => .eq (a.subst σ) (b.subst σ)
  | _, _, _, σ, .rel s args => .rel s fun i => (args i).subst σ
  | _, _, _, _, .bot => .bot
  | _, _, _, σ, .neg p => .neg (p.subst σ)
  | _, _, _, σ, .conj p q => .conj (p.subst σ) (q.subst σ)
  | _, _, _, σ, .disj p q => .disj (p.subst σ) (q.subst σ)
  | _, _, _, σ, .imp p q => .imp (p.subst σ) (q.subst σ)
  | _, _, _, σ, .all p => .all (p.subst (lift σ))
  | _, _, _, σ, .ex p => .ex (p.subst (lift σ))

abbrev inst (e : Expr t (k + 1)) (a : Term k) := e.subst (Fin.cases a var)

/-- The definition of `If` in LK0. -/
def cond (p : Formula k) (x y : Term k) : Term k :=
  .the (.conj (.imp p.shift (.eq (.var 0) x.shift)) (.imp (.neg p.shift) (.eq (.var 0) y.shift)))

abbrev Value (M : Model) : Kind → Type
  | .term => M.carrier
  | .form => Prop

noncomputable def interpret (M : DescriptionModel) :
    {t : Kind} → {k : ℕ} → (Fin k → M.base.carrier) → Expr t k → Value M.base t
  | _, _, ρ, .var i => ρ i
  | _, _, ρ, .app s args => M.base.op s fun i => (args i).interpret M ρ
  | _, _, ρ, .the p => M.select fun x => p.interpret M (Fin.cons x ρ)
  | _, _, ρ, .eq a b => a.interpret M ρ = b.interpret M ρ
  | _, _, ρ, .rel s args => M.base.rel s fun i => (args i).interpret M ρ
  | _, _, _, .bot => False
  | _, _, ρ, .neg p => ¬ p.interpret M ρ
  | _, _, ρ, .conj p q => p.interpret M ρ ∧ q.interpret M ρ
  | _, _, ρ, .disj p q => p.interpret M ρ ∨ q.interpret M ρ
  | _, _, ρ, .imp p q => p.interpret M ρ → q.interpret M ρ
  | _, _, ρ, .all p => ∀ x : M.base.carrier, p.interpret M (Fin.cons x ρ)
  | _, _, ρ, .ex p => ∃ x : M.base.carrier, p.interpret M (Fin.cons x ρ)

/-- The native UFOL structure determines one interpretation with a fixed default. -/
noncomputable def describe (M : Model) (p : M.carrier → Prop) : M.carrier :=
  (DescriptionModel.fixed M).select p

noncomputable def eval (M : Model) {t : Kind} {k : ℕ} (ρ : Fin k → M.carrier) (e : Expr t k) : Value M t :=
  interpret (DescriptionModel.fixed M) ρ e

end Expr
end Silmaril.Logic.Isabelle.Logics.LK0
