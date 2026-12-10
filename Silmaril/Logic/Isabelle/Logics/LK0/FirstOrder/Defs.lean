module

public import Silmaril.Logic.Isabelle.Logics.LK0.Syntax.Thms

/-!
# Isabelle2026 LK0 judgment schemata

An external tree assumption, a local Pure assumption, and a formula in an
antecedent are different things. Implication discharge in LK needs this
distinction. Reflection has a *meta*-equality conclusion.
-/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder

abbrev Side (k : ℕ) := List (Formula k)
abbrev Seq (k : ℕ) := Sequent (Formula k)

inductive Fact (k : ℕ) where
  | seq (s : Seq k)
  | termEq (a b : Term k)
  | formEq (p q : Formula k)
  | seqEq (s t : Seq k)

structure Judgment where
  k : ℕ
  hyps : List (Fact k)
  goal : Fact k

variable {k : ℕ}

abbrev claim (γ : List (Fact k)) (p : Fact k) : Judgment := ⟨k, γ, p⟩
abbrev seq (γ : List (Fact k)) (h e : Side k) : Judgment := claim γ (.seq (h, e))

def shiftSide (h : Side k) : Side (k + 1) := h.map Expr.shift
def shiftSeq (s : Seq k) : Seq (k + 1) := (shiftSide s.1, shiftSide s.2)
def instSide (h : Side (k + 1)) (a : Term k) := h.map fun p => p.inst a

def Fact.shift : Fact k → Fact (k + 1)
  | .seq s => .seq (shiftSeq s)
  | .termEq a b => .termEq a.shift b.shift
  | .formEq p q => .formEq p.shift q.shift
  | .seqEq s t => .seqEq (shiftSeq s) (shiftSeq t)

def seqNumber (s : Seq k) :=
  Nat.pair (Encodable.encode (s.1.map Expr.number)) (Encodable.encode (s.2.map Expr.number))

def Fact.number : Fact k → ℕ
  | .seq s => Nat.pair 0 (seqNumber s)
  | .termEq a b => Nat.pair 1 (Nat.pair a.number b.number)
  | .formEq p q => Nat.pair 2 (Nat.pair p.number q.number)
  | .seqEq s t => Nat.pair 3 (Nat.pair (seqNumber s) (seqNumber t))

def Judgment.number (j : Judgment) :=
  Nat.pair j.k (Nat.pair (Encodable.encode (j.hyps.map Fact.number)) j.goal.number)

inductive Rule where
  | prop (r : LK0.Rule)
  | allR | allL | exR | exL | refl | subst | the | eqReflection | iffReflection
  | hyp | weaken | metaCut | shift | termToObj | formToObj | theCong | seqRefl | seqSym | seqUse
  deriving DecidableEq

/-- The LK0 schemata plus the indicated structural and equality operations of Pure.
In the eigenvariable premises even the local Pure hypotheses must be shifted. -/
inductive Step : Rule → List Judgment → Judgment → Prop where
  | prop {k : ℕ} (γ : List (Fact k)) {r ps c} (h : LK0.Step (ops k) r ps c) :
      Step (.prop r) (ps.map (fun s => claim γ (.seq s))) (claim γ (.seq c))
  | allR {k : ℕ} (γ : List (Fact k)) (h e p f) :
      Step .allR [seq (γ.map Fact.shift) (shiftSide h) (shiftSide e ++ p :: shiftSide f)]
        (seq γ h (e ++ .all p :: f))
  | allL {k : ℕ} (γ : List (Fact k)) (h p g e a) :
      Step .allL [seq γ (h ++ p.inst a :: g ++ [.all p]) e] (seq γ (h ++ .all p :: g) e)
  | exR {k : ℕ} (γ : List (Fact k)) (h e p f a) :
      Step .exR [seq γ h (e ++ p.inst a :: f ++ [.ex p])] (seq γ h (e ++ .ex p :: f))
  | exL {k : ℕ} (γ : List (Fact k)) (h p g e) :
      Step .exL [seq (γ.map Fact.shift) (shiftSide h ++ p :: shiftSide g) (shiftSide e)]
        (seq γ (h ++ .ex p :: g) e)
  | refl {k : ℕ} (γ : List (Fact k)) (h e a f) : Step .refl [] (seq γ h (e ++ .eq a a :: f))
  | subst {k : ℕ} (γ : List (Fact k)) (h g e a b) :
      Step .subst [seq γ (instSide h a ++ instSide g a) (instSide e a)]
        (seq γ (instSide h b ++ .eq a b :: instSide g b) (instSide e b))
  | the {k : ℕ} (γ : List (Fact k)) (h e p a f) :
      Step .the [seq γ h (e ++ p.inst a :: f),
        seq (γ.map Fact.shift) (shiftSide h ++ [p])
          (shiftSide e ++ .eq (.var 0) a.shift :: shiftSide f)]
        (seq γ h (e ++ p.inst (.the p) :: f))
  | eqReflection {k : ℕ} (γ : List (Fact k)) (a b) :
      Step .eqReflection [seq γ [] [.eq a b]] (claim γ (.termEq a b))
  | iffReflection {k : ℕ} (γ : List (Fact k)) (p q) :
      Step .iffReflection [seq γ [] [(ops k).iff p q]] (claim γ (.formEq p q))
  | hyp {k : ℕ} (γ : List (Fact k)) (p) (h : p ∈ γ) : Step .hyp [] (claim γ p)
  | weaken {k : ℕ} (γ δ : List (Fact k)) (p) (h : γ ⊆ δ) : Step .weaken [claim γ p] (claim δ p)
  | metaCut {k : ℕ} (γ : List (Fact k)) (p q) :
      Step .metaCut [claim γ p, claim (p :: γ) q] (claim γ q)
  | shift {k : ℕ} (γ : List (Fact k)) (p) : Step .shift [claim γ p] (claim (γ.map Fact.shift) p.shift)
  | termToObj {k : ℕ} (γ : List (Fact k)) (a b) :
      Step .termToObj [claim γ (.termEq a b)] (seq γ [] [.eq a b])
  | formToObj {k : ℕ} (γ : List (Fact k)) (p q) :
      Step .formToObj [claim γ (.formEq p q)] (seq γ [] [(ops k).iff p q])
  | theCong {k : ℕ} (γ : List (Fact k)) (p q) :
      Step .theCong [claim (γ.map Fact.shift) (.formEq p q)] (claim γ (.termEq (.the p) (.the q)))
  | seqRefl {k : ℕ} (γ : List (Fact k)) (s) : Step .seqRefl [] (claim γ (.seqEq s s))
  | seqSym {k : ℕ} (γ : List (Fact k)) (s t) :
      Step .seqSym [claim γ (.seqEq s t)] (claim γ (.seqEq t s))
  | seqUse {k : ℕ} (γ : List (Fact k)) (s t) :
      Step .seqUse [claim γ (.seqEq s t), claim γ (.seq s)] (claim γ (.seq t))

def system : Consequence.DerivationSystem Judgment := ⟨Rule, Step⟩

def propositional (γ : List (Fact k)) : (LK0.system (ops k)).Hom system :=
  ⟨fun s => claim γ (.seq s), Rule.prop, fun _ _ _ h => .prop γ h⟩

def Fact.interpret (M : DescriptionModel) (ρ : Fin k → M.base.carrier) : Fact k → Prop
  | .seq s => Holds (Expr.interpret M ρ) s
  | .termEq a b => a.interpret M ρ = b.interpret M ρ
  | .formEq p q => p.interpret M ρ = q.interpret M ρ
  | .seqEq s t => Holds (Expr.interpret M ρ) s = Holds (Expr.interpret M ρ) t

def valid (M : DescriptionModel) (j : Judgment) : Prop :=
  ∀ ρ : Fin j.k → M.base.carrier, (∀ p ∈ j.hyps, p.interpret M ρ) → j.goal.interpret M ρ

def Fact.holds (M : Model) (ρ : Fin k → M.carrier) (a : Fact k) : Prop :=
  a.interpret (DescriptionModel.fixed M) ρ

/-- Free parameters are universally closed *outside* the local assumptions. -/
def sat (M : Model) (j : Judgment) : Prop :=
  ∀ ρ : Fin j.k → M.carrier, (∀ p ∈ j.hyps, p.holds M ρ) → j.goal.holds M ρ

def available (A : Set Model) (γ : List (Fact k)) : Prop :=
  ∀ M ∈ A, ∀ ρ : Fin k → M.carrier, ∀ p ∈ γ, p.holds M ρ

/-- A global reading of local premises. This distinguishes LK0 from LK. -/
def globalSat (A : Set Model) (j : Judgment) : Prop :=
  available A j.hyps → ∀ M ∈ A, ∀ ρ : Fin j.k → M.carrier, j.goal.holds M ρ

end Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder
