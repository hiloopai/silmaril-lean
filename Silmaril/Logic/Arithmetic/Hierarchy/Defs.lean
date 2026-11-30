module

public import Silmaril.Logic.Arithmetic.Semantics

@[expose] public section

/-! Explicit prenex syntax for the arithmetical hierarchy over standard ℕ. -/

namespace Silmaril.Logic.Arithmetic.Hierarchy

variable {n m : ℕ}

/-- Bounded matrices in the usual arithmetic signature. A bound is in the outer
scope, so it cannot mention the variable being bounded. Non-strict order can
be written as `s < S(t)`. -/
inductive BoundedFormula : ℕ → Type where
  | bot {n : ℕ} : BoundedFormula n
  | equal {n : ℕ} : Term n → Term n → BoundedFormula n
  | less {n : ℕ} : Term n → Term n → BoundedFormula n
  | imp {n : ℕ} : BoundedFormula n → BoundedFormula n → BoundedFormula n
  | conj {n : ℕ} : BoundedFormula n → BoundedFormula n → BoundedFormula n
  | disj {n : ℕ} : BoundedFormula n → BoundedFormula n → BoundedFormula n
  | all {n : ℕ} : Term n → BoundedFormula (n + 1) → BoundedFormula n
  | ex {n : ℕ} : Term n → BoundedFormula (n + 1) → BoundedFormula n

namespace BoundedFormula

abbrev neg (p : BoundedFormula n) : BoundedFormula n := .imp p .bot

/-- Compile into the existing proof calculus. The order macro introduces its own
existential witness. Bounded quantifiers use implication and conjunction guards. -/
def toFormula : {n : ℕ} → BoundedFormula n → Formula n
  | _, .bot => .bot
  | _, .equal s t => .equal s t
  | _, .less s t => .strictOrder s t
  | _, .imp p q => .imp p.toFormula q.toFormula
  | _, .conj p q => .conj p.toFormula q.toFormula
  | _, .disj p q => .disj p.toFormula q.toFormula
  | _, .all t p => .all (.imp (.strictOrder (.var 0) t.shift) p.toFormula)
  | _, .ex t p => .ex (.conj (.strictOrder (.var 0) t.shift) p.toFormula)

/-- Standard interpretation with quantification directly over numbers below the bound. -/
def Realize : {n : ℕ} → Assignment n → BoundedFormula n → Prop
  | _, _, .bot => False
  | _, e, .equal s t => s.eval e = t.eval e
  | _, e, .less s t => s.eval e < t.eval e
  | _, e, .imp p q => p.Realize e → q.Realize e
  | _, e, .conj p q => p.Realize e ∧ q.Realize e
  | _, e, .disj p q => p.Realize e ∨ q.Realize e
  | _, e, .all t p => ∀ x, x < t.eval e → p.Realize (extend e x)
  | _, e, .ex t p => ∃ x, x < t.eval e ∧ p.Realize (extend e x)

def rename : {n m : ℕ} → (Fin n → Fin m) → BoundedFormula n → BoundedFormula m
  | _, _, _, .bot => .bot
  | _, _, ρ, .equal s t => .equal (s.rename ρ) (t.rename ρ)
  | _, _, ρ, .less s t => .less (s.rename ρ) (t.rename ρ)
  | _, _, ρ, .imp p q => .imp (p.rename ρ) (q.rename ρ)
  | _, _, ρ, .conj p q => .conj (p.rename ρ) (q.rename ρ)
  | _, _, ρ, .disj p q => .disj (p.rename ρ) (q.rename ρ)
  | _, _, ρ, .all t p => .all (t.rename ρ) (p.rename (Formula.liftRename ρ))
  | _, _, ρ, .ex t p => .ex (t.rename ρ) (p.rename (Formula.liftRename ρ))

end BoundedFormula

inductive Quantifier where
  | ex
  | all

namespace Quantifier

def dual : Quantifier → Quantifier
  | .ex => .all
  | .all => .ex

def bind : Quantifier → Formula (n + 1) → Formula n
  | .ex => .ex
  | .all => .all

def holds : Quantifier → (ℕ → Prop) → Prop
  | .ex, p => ∃ x, p x
  | .all, p => ∀ x, p x

/-- Close a block of the given width, with index zero bound innermost. -/
def close (q : Quantifier) : (width : ℕ) → Formula (n + width) → Formula n
  | 0, p => p
  | k + 1, p => q.close k (q.bind p)

def realizeBlock (q : Quantifier) (e : Assignment n) :
    (width : ℕ) → (Assignment (n + width) → Prop) → Prop
  | 0, p => p e
  | k + 1, p => q.realizeBlock e k (fun a => q.holds (fun x => p (extend a x)))

def liftRename (ρ : Fin n → Fin m) : (k : ℕ) → Fin (n + k) → Fin (m + k)
  | 0 => ρ
  | k + 1 => Formula.liftRename (liftRename ρ k)

end Quantifier

/-- Exactly `level` alternating nonempty blocks starting with `q`, in scope
`n`. A block stores its width minus one. Level zero is a bounded matrix. -/
inductive Prenex : Quantifier → ℕ → ℕ → Type where
  | matrix {q : Quantifier} {n : ℕ} : BoundedFormula n → Prenex q 0 n
  | block {q : Quantifier} {level n : ℕ} (width : ℕ) :
      Prenex q.dual level (n + (width + 1)) → Prenex q (level + 1) n

abbrev Sigma (level n : ℕ) := Prenex .ex level n
abbrev Pi (level n : ℕ) := Prenex .all level n

namespace Prenex

variable {q : Quantifier} {level : ℕ}

def toFormula : {q : Quantifier} → {level n : ℕ} → Prenex q level n → Formula n
  | _, _, _, .matrix p => p.toFormula
  | q, _, _, .block k p => q.close (k + 1) p.toFormula

def Realize : {q : Quantifier} → {level n : ℕ} → Prenex q level n → Assignment n → Prop
  | _, _, _, .matrix p, e => p.Realize e
  | q, _, _, .block k p, e => q.realizeBlock e (k + 1) p.Realize

def rename : {q : Quantifier} → {level n m : ℕ} → Prenex q level n → (Fin n → Fin m) → Prenex q level m
  | _, _, _, _, .matrix p, ρ => .matrix (p.rename ρ)
  | _, _, _, _, .block k p, ρ => .block k (p.rename (Quantifier.liftRename ρ (k + 1)))

/-- Negate a presentation by swapping each block and negating the bounded matrix. -/
def dual : {q : Quantifier} → {level n : ℕ} → Prenex q level n → Prenex q.dual level n
  | _, _, _, .matrix p => .matrix p.neg
  | _, _, _, .block k p => .block k p.dual

/-- Increase the level at the same starting polarity by appending a vacuous block. -/
def pad : {q : Quantifier} → {level n : ℕ} → Prenex q level n → Prenex q (level + 1) n
  | _, _, _, .matrix p => .block 0 (.matrix (p.rename Fin.succ))
  | _, _, _, .block k p => .block k p.pad

/-- Increase the level at the opposite starting polarity by prefixing a vacuous block. -/
def padDual : {q : Quantifier} → {level n : ℕ} → Prenex q level n →
    Prenex q.dual (level + 1) n
  | .ex, _, _, p => .block 0 (p.rename Fin.succ)
  | .all, _, _, p => .block 0 (p.rename Fin.succ)

end Prenex

/-- Syntactic membership in the base arithmetic formula language. -/
def IsPrenex (q : Quantifier) (level : ℕ) (φ : Formula n) : Prop :=
  ∃ p : Prenex q level n, p.toFormula = φ

abbrev IsSigma (level : ℕ) (φ : Formula n) := IsPrenex .ex level φ
abbrev IsPi (level : ℕ) (φ : Formula n) := IsPrenex .all level φ

/-- Standard-model saturation of prenex syntax on native formulas. -/
def IsSemanticallyPrenex (q : Quantifier) (level : ℕ) (φ : Formula n) : Prop :=
  ∃ p : Prenex q level n, ∀ e, φ.eval e ↔ p.Realize e

abbrev IsSemanticallySigma (level : ℕ) (φ : Formula n) := IsSemanticallyPrenex .ex level φ
abbrev IsSemanticallyPi (level : ℕ) (φ : Formula n) := IsSemanticallyPrenex .all level φ

end Silmaril.Logic.Arithmetic.Hierarchy
