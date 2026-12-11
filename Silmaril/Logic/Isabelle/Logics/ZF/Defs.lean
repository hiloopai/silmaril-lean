module

public import Silmaril.Logic.Isabelle.Logics.FOL.Thms
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fin.VecNotation

/-!
# The primitive set operations and schemes of Isabelle2026 ZF_Base

The predicate argument of PrimReplace is represented by a numbered function
symbol. Its free parameters remain ordinary term arguments. The number is
strictly above the symbols used in the predicate, allowing nested instances.
-/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

open FOL (Term Formula Seq)
variable {k l : ℕ}

/-- Maximum function symbol occurring in a term. -/
def termBound : Term k → ℕ
  | .var _ => 0
  | .app o ts => max o (Finset.univ.sup fun i => termBound (ts i))

/-- Only function symbols participate in the replacement dependency order. -/
def bound : {k : ℕ} → Formula k → ℕ
  | _, .eq a b => max (termBound a) (termBound b)
  | _, .rel _ ts => Finset.univ.sup fun i => termBound (ts i)
  | _, .bot => 0
  | _, .conj P Q | _, .disj P Q | _, .imp P Q => max (bound P) (bound Q)
  | _, .all P | _, .ex P => bound P

def symbol (P : Formula k) : ℕ := Nat.pair (bound P) P.code + 4

def mem (a b : Term k) : Formula k := .rel 0 ![a, b]
def zero : Term k := .app 0 ![]
def inf : Term k := .app 1 ![]
def pow (a : Term k) : Term k := .app 2 ![a]
def union (a : Term k) : Term k := .app 3 ![a]

/-- Index 0 is the output, 1 the input, and indices from 2 are parameters. -/
def atPair (P : Formula (l + 2)) (σ : Fin l → Term k) (x y : Term k) : Formula k :=
  P.subst (Fin.cons y (Fin.cons x σ))

def primReplace (A : Term k) (P : Formula (l + 2)) (σ : Fin l → Term k) : Term k :=
  .app (symbol P) (Fin.cons A σ)

/-- The functional part used by the source's derived Replace. -/
def uniquePart (P : Formula (l + 2)) : Formula (l + 2) :=
  .conj P (.all (.imp (atPair P (fun i => .var i.succ.succ.succ) (.var 2) (.var 0))
    (.eq (.var 0) (.var 1))))

/-- The unordered pair construction in ZF_Base, using 0 and Pow(0) as indices. -/
def pairGraph : Formula 4 :=
  .disj (.conj (.eq (.var 1) zero) (.eq (.var 0) (.var 2)))
    (.conj (.eq (.var 1) (pow zero)) (.eq (.var 0) (.var 3)))

def upair (a b : Term k) : Term k :=
  primReplace (pow (pow zero)) (uniquePart pairGraph) ![a, b]

def succ (a : Term k) : Term k := union (upair (upair a a) a)

def subset (A B : Term k) : Formula k :=
  .all (.imp (mem (.var 0) A.shift) (mem (.var 0) B.shift))

def extension (A B : Term k) : Formula k :=
  Formula.iff (.eq A B) (.conj (subset A B) (subset B A))

def unionIff (A C : Term k) : Formula k :=
  (mem A (union C)).iff (.ex (.conj (mem (.var 0) C.shift) (mem A.shift (.var 0))))

def powIff (A B : Term k) : Formula k := (mem A (pow B)).iff (subset A B)

def infinity : Formula k :=
  .conj (mem zero inf) (.all (.imp (mem (.var 0) inf) (mem (succ (.var 0)) inf)))

def foundation (A : Term k) : Formula k :=
  .disj (.eq A zero) (.ex (.conj (mem (.var 0) A.shift)
    (.all (.imp (mem (.var 0) (.var 1)) (mem (.var 0) A.shift.shift).neg))))

/-- At most one output for each input in A. No totality assumption. -/
def functional (A : Term k) (P : Formula (l + 2)) (σ : Fin l → Term k) : Formula k :=
  let τ := fun i => (σ i).shift.shift.shift
  .all (.imp (mem (.var 0) A.shift) (.all (.all (.imp
    (.conj (atPair P τ (.var 2) (.var 1)) (atPair P τ (.var 2) (.var 0)))
    (.eq (.var 1) (.var 0))))))

def replacement (A b : Term k) (P : Formula (l + 2)) (σ : Fin l → Term k) : Formula k :=
  (mem b (primReplace A P σ)).iff (.ex (.conj (mem (.var 0) A.shift)
    (atPair P (fun i => (σ i).shift) (.var 0) b.shift)))

inductive Rule
  | fol (r : FOL.Rule)
  | extension | unionIff | powIff | infinity | foundation | replacement

/-- The six schemes of ZF_Base. Replacement has an inference premise. -/
inductive Step : Rule → List Seq → Seq → Prop
  | fol {r ps j} (h : FOL.Step r ps j) : Step (.fol r) ps j
  | extension {k Γ A B} : Step .extension [] ⟨k, Γ, ZF.extension A B⟩
  | unionIff {k Γ A C} : Step .unionIff [] ⟨k, Γ, ZF.unionIff A C⟩
  | powIff {k Γ A B} : Step .powIff [] ⟨k, Γ, ZF.powIff A B⟩
  | infinity {k Γ} : Step .infinity [] ⟨k, Γ, ZF.infinity⟩
  | foundation {k Γ A} : Step .foundation [] ⟨k, Γ, ZF.foundation A⟩
  | replacement {k l Γ A b} {P : Formula (l + 2)} {σ : Fin l → Term k} :
      Step .replacement [⟨k, Γ, functional A P σ⟩] ⟨k, Γ, ZF.replacement A b P σ⟩

def system : Consequence.DerivationSystem Seq := ⟨Rule, Step⟩

def ofFOL : FOL.system.Hom system :=
  ⟨id, Rule.fol, fun _ _ _ h => by rw [List.map_id]; exact Step.fol h⟩

end Silmaril.Logic.Isabelle.Logics.ZF
