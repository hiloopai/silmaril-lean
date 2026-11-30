module

public import Silmaril.Logic.Arithmetic.Hierarchy.Defs

@[expose] public section

/-! The finite analytical hierarchy over standard ℕ and its full powerset. -/

namespace Silmaril.Logic.AnalyticalHierarchy

open Arithmetic (Assignment Formula Term extend)
open Arithmetic.Hierarchy (Quantifier)

variable {n m s t : ℕ} {q : Quantifier} {level : ℕ}

abbrev SetAssignment (s : ℕ) := Fin s → Set ℕ

namespace SetAssignment

/-- Set slots are ordered from outermost to innermost. Append the new block on the right. -/
def append {k : ℕ} (a : SetAssignment s) (b : SetAssignment k) : SetAssignment (s + k) :=
  Fin.addCases a b

end SetAssignment

/-- Arithmetical matrices in number scope `n` and set scope `s`. Number binders introduce
index zero, as in native arithmetic. A matrix's only access to a set is by membership. -/
inductive Matrix : ℕ → ℕ → Type where
  | bot {n s : ℕ} : Matrix n s
  | equal {n s : ℕ} : Term n → Term n → Matrix n s
  | member {n s : ℕ} : Term n → Fin s → Matrix n s
  | imp {n s : ℕ} : Matrix n s → Matrix n s → Matrix n s
  | conj {n s : ℕ} : Matrix n s → Matrix n s → Matrix n s
  | disj {n s : ℕ} : Matrix n s → Matrix n s → Matrix n s
  | all {n s : ℕ} : Matrix (n + 1) s → Matrix n s
  | ex {n s : ℕ} : Matrix (n + 1) s → Matrix n s

namespace Matrix

abbrev neg (p : Matrix n s) : Matrix n s := .imp p .bot

/-- Standard arithmetic with membership in the sets supplied by the assignment. -/
def Realize : {n s : ℕ} → Matrix n s → Assignment n → SetAssignment s → Prop
  | _, _, .bot, _, _ => False
  | _, _, .equal u v, e, _ => u.eval e = v.eval e
  | _, _, .member u i, e, a => u.eval e ∈ a i
  | _, _, .imp p r, e, a => p.Realize e a → r.Realize e a
  | _, _, .conj p r, e, a => p.Realize e a ∧ r.Realize e a
  | _, _, .disj p r, e, a => p.Realize e a ∨ r.Realize e a
  | _, _, .all p, e, a => ∀ x, p.Realize (extend e x) a
  | _, _, .ex p, e, a => ∃ x, p.Realize (extend e x) a

/-- Simultaneous renaming in both scopes, lifting the number map under number binders. -/
def rename : {n m : ℕ} → (Fin n → Fin m) → (Fin s → Fin t) → Matrix n s → Matrix m t
  | _, _, _, _, .bot => .bot
  | _, _, ρ, _, .equal u v => .equal (u.rename ρ) (v.rename ρ)
  | _, _, ρ, σ, .member u i => .member (u.rename ρ) (σ i)
  | _, _, ρ, σ, .imp p r => .imp (p.rename ρ σ) (r.rename ρ σ)
  | _, _, ρ, σ, .conj p r => .conj (p.rename ρ σ) (r.rename ρ σ)
  | _, _, ρ, σ, .disj p r => .disj (p.rename ρ σ) (r.rename ρ σ)
  | _, _, ρ, σ, .all p => .all (p.rename (Formula.liftRename ρ) σ)
  | _, _, ρ, σ, .ex p => .ex (p.rename (Formula.liftRename ρ) σ)

/-- Embed native arithmetic in any set scope. The result uses no set slots. -/
def ofArithmetic : {n : ℕ} → Formula n → Matrix n s
  | _, .bot => .bot
  | _, .equal u v => .equal u v
  | _, .imp p r => .imp (ofArithmetic p) (ofArithmetic r)
  | _, .conj p r => .conj (ofArithmetic p) (ofArithmetic r)
  | _, .disj p r => .disj (ofArithmetic p) (ofArithmetic r)
  | _, .all p => .all (ofArithmetic p)
  | _, .ex p => .ex (ofArithmetic p)

/-- View a bounded arithmetic presentation as an arithmetical matrix. -/
def ofBounded (p : Arithmetic.Hierarchy.BoundedFormula n) : Matrix n s :=
  ofArithmetic p.toFormula

end Matrix

namespace SetBlock

/-- Quantify over every tuple of subsets of ℕ of the given width. -/
def holds (q : Quantifier) {k : ℕ} (P : SetAssignment k → Prop) : Prop :=
  match q with
  | .ex => ∃ b, P b
  | .all => ∀ b, P b

/-- Rename the original slots and the block slots independently. -/
def renameSlots {k l : ℕ} (σ : Fin s → Fin t) (τ : Fin k → Fin l) :
    Fin (s + k) → Fin (t + l) :=
  Fin.addCases (Fin.castAdd l ∘ σ) (Fin.natAdd t ∘ τ)

/-- Keep the new block fixed when renaming the outer set slots. -/
abbrev liftRename (σ : Fin s → Fin t) (k : ℕ) : Fin (s + k) → Fin (t + k) :=
  renameSlots σ id

end SetBlock

/-- Exactly `level` alternating nonempty set blocks starting with `q`.
The width field stores the number of set binders minus one. Number binders
occur inside the matrix at any depth and do not contribute to `level`. -/
inductive Prenex : Quantifier → ℕ → ℕ → ℕ → Type where
  | matrix {q : Quantifier} {n s : ℕ} : Matrix n s → Prenex q 0 n s
  | block {q : Quantifier} {level n s : ℕ} (width : ℕ) :
      Prenex q.dual level n (s + (width + 1)) → Prenex q (level + 1) n s

abbrev Sigma (level n s : ℕ) := Prenex .ex level n s
abbrev Pi (level n s : ℕ) := Prenex .all level n s

/-- Lightface Σ¹ presentations have zero free set slots. Number parameters are allowed. -/
abbrev LightfaceSigma (level n : ℕ) := Sigma level n 0

/-- Lightface Π¹ presentations have zero free set slots. Number parameters are allowed. -/
abbrev LightfacePi (level n : ℕ) := Pi level n 0

/-- Binary connectives preserved by merging prefixes of the same level and polarity. -/
inductive Connective where
  | conj
  | disj

namespace Connective

def onMatrix : Connective → Matrix n s → Matrix n s → Matrix n s
  | .conj => .conj
  | .disj => .disj

def Holds : Connective → Prop → Prop → Prop
  | .conj => And
  | .disj => Or

end Connective

namespace Prenex

/-- Extract the arithmetical matrix of a level-zero presentation. -/
def toMatrix : Prenex q 0 n s → Matrix n s
  | .matrix p => p

/-- Full realization with explicit number and set assignments. -/
def Realize : {q : Quantifier} → {level s : ℕ} →
    Prenex q level n s → Assignment n → SetAssignment s → Prop
  | _, _, _, .matrix p, e, a => p.Realize e a
  | q, _, _, .block k p, e, a => SetBlock.holds q (fun b : SetAssignment (k + 1) =>
      p.Realize e (a.append b))

def rename : {q : Quantifier} → {level s t : ℕ} → (Fin n → Fin m) → (Fin s → Fin t) →
    Prenex q level n s → Prenex q level m t
  | _, _, _, _, ρ, σ, .matrix p => .matrix (p.rename ρ σ)
  | _, _, _, _, ρ, σ, .block k p => .block k (p.rename ρ (SetBlock.liftRename σ (k + 1)))

/-- Flip each set block and negate the matrix. -/
def dual : {q : Quantifier} → {level s : ℕ} → Prenex q level n s → Prenex q.dual level n s
  | _, _, _, .matrix p => .matrix p.neg
  | _, _, _, .block k p => .block k p.dual

/-- Append a vacuous one-variable block at the innermost end. -/
def pad : {q : Quantifier} → {level s : ℕ} → Prenex q level n s → Prenex q (level + 1) n s
  | _, _, _, .matrix p => .block 0 (.matrix (p.rename id (Fin.castAdd 1)))
  | _, _, _, .block k p => .block k p.pad

/-- Prefix a vacuous one-variable block at the opposite polarity. -/
def padDual : {q : Quantifier} → Prenex q level n s → Prenex q.dual (level + 1) n s
  | .ex, p => .block 0 (p.rename id (Fin.castAdd 1))
  | .all, p => .block 0 (p.rename id (Fin.castAdd 1))

/-- Combine two prefixes after mapping their free set slots into a common scope.
At each block the left tuple of bound slots precedes the right tuple. -/
def combineAlong (c : Connective) : {q : Quantifier} → {level s t u : ℕ} →
    (Fin s → Fin u) → (Fin t → Fin u) →
    Prenex q level n s → Prenex q level n t → Prenex q level n u
  | _, _, _, _, _, left, right, .matrix p, .matrix r =>
      .matrix (c.onMatrix (p.rename id left) (r.rename id right))
  | _, _, _, _, _, left, right, .block k p, .block l r =>
      .block (k + 1 + l) (combineAlong c (SetBlock.renameSlots left (Fin.castAdd (l + 1)))
        (SetBlock.renameSlots right (Fin.natAdd (k + 1))) p r)

/-- Merge equal-polarity, equal-level prefixes, keeping their free slots shared. -/
def combine (c : Connective) (p r : Prenex q level n s) : Prenex q level n s :=
  combineAlong c id id p r

/-- All native number quantification belongs to the analytical level-zero matrix. -/
def ofArithmetic (p : Formula n) : Prenex q 0 n s := .matrix (Matrix.ofArithmetic p)

/-- Embed a native arithmetical hierarchy presentation, at any arithmetic level,
into analytical level zero. -/
def ofArithmeticPrenex {r : Quantifier} (p : Arithmetic.Hierarchy.Prenex r level n) :
    Prenex q 0 n s := ofArithmetic p.toFormula

end Prenex

/-- Saturation under full standard realization, uniformly in both kinds of free
slots. The input predicate describes the relation to be presented. Its Lean
definition does not become part of the object language. -/
def IsSemanticallyPrenex (q : Quantifier) (level : ℕ)
    (P : Assignment n → SetAssignment s → Prop) : Prop :=
  ∃ p : Prenex q level n s, ∀ e a, P e a ↔ p.Realize e a

abbrev IsSemanticallySigma (level : ℕ) (P : Assignment n → SetAssignment s → Prop) :=
  IsSemanticallyPrenex .ex level P

abbrev IsSemanticallyPi (level : ℕ) (P : Assignment n → SetAssignment s → Prop) :=
  IsSemanticallyPrenex .all level P

/-- Semantic lightface classification of relations on the number parameters alone. -/
abbrev IsLightface (q : Quantifier) (level : ℕ) (P : Assignment n → Prop) :=
  IsSemanticallyPrenex (s := 0) q level (fun e _ => P e)

namespace Graph

/-- An injective polynomial coding of ordered pairs, expressible by native arithmetic terms. -/
def pair (x y : ℕ) : ℕ := (x + y) * (x + y) + x

def pairTerm (x y : Term n) : Term n :=
  .add (.mul (.add x y) (.add x y)) x

/-- The graph atom for an input/output pair and a set slot. -/
def atom (i : Fin s) (x y : Term n) : Matrix n s :=
  .member (pairTerm x y) i

/-- Codes of the graph of a total number function. -/
def encode (f : ℕ → ℕ) : Set ℕ := {z | ∃ x, z = pair x (f x)}

/-- Totality, single-valuedness, and the requirement that every member code a pair. -/
def IsGraph (G : Set ℕ) : Prop :=
  (∀ x, ∃ y, pair x y ∈ G) ∧
  (∀ x y z, pair x y ∈ G → pair x z ∈ G → y = z) ∧
  (∀ c ∈ G, ∃ x y, c = pair x y)

/-- Arithmetical guard for a set slot representing a total number function. -/
def guard (i : Fin s) : Matrix n s :=
  let x : Term (n + 1 + 1 + 1) := .var (Fin.succ (Fin.succ 0))
  let y : Term (n + 1 + 1 + 1) := .var (Fin.succ 0)
  let z : Term (n + 1 + 1 + 1) := .var 0
  let total : Matrix n s := .all (.ex (atom i (.var (Fin.succ 0)) (.var 0)))
  let singleValued : Matrix n s :=
    .all (.all (.all (.imp (atom i x y) (.imp (atom i x z) (.equal y z)))))
  let coded : Matrix n s :=
    .all (.imp (.member (.var 0) i) (.ex (.ex (.equal x (pairTerm y z)))))
  .conj total (.conj singleValued coded)

end Graph

end Silmaril.Logic.AnalyticalHierarchy
