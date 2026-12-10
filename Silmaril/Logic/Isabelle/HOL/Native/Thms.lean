module

public import Silmaril.Logic.Isabelle.HOL.Native.Rules
public import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Thms
import Silmaril.Proofs.Logic.Isabelle.HOL.Native.Operations
import Silmaril.Proofs.Logic.Isabelle.HOL.Native.Models

@[expose] public section

/-! # Soundness in the full-function HOL models of Pure -/

namespace Silmaril.Logic.Isabelle.HOL.Native

open CategoryTheory Institution HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {S : HolSig} {sig : Signature} {Γ : List Ty} {A : Ty}

theorem expand_models (M : Model.{u} S.sig) :
    Discrete.mk (expand M) ∈ (Pure.room S).modelsOf (theory.obj S) :=
  Proofs.expand_models M

theorem models_iff (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ (Pure.room S).modelsOf (theory.obj S) ↔ M.judge = Carrier.Truth :=
  ⟨fun h => (Isabelle.HOL.models_iff M).mp (fun p hp => h p (includes S hp)), by
    rcases M with ⟨m, j⟩
    rintro rfl
    exact expand_models m⟩

theorem admitted_eq (S : HolSig) :
    AxiomFamily.admitted Pure.inst.{u} S Isabelle.HOL.axioms = AxiomFamily.admitted Pure.inst.{u} S theory :=
  Set.ext fun M => (Isabelle.HOL.models_iff M.as).trans (models_iff M.as).symm

theorem closure_eq : AxiomFamily.semanticClosure Pure.inst.{u} Isabelle.HOL.axioms =
    AxiomFamily.semanticClosure Pure.inst.{u} theory :=
  (AxiomFamily.semanticClosure_eq_iff Pure.inst.{u} _ _).mpr admitted_eq

/-- The inclusion induces an isomorphism of institutions. The comparison
uses semantic closure and makes no claim of deductive equivalence. -/
theorem inclusion_isIso : IsIso (family.{u}.map (homOfLE includes)) :=
  AxiomFamily.isIso_comorphism Pure.inst.{u} includes closure_eq

/-- With the same global premises either presentation can be used by
the existing HOL sequent and Lem consequence transfers. -/
theorem entails_iff (Δ : Set (Pure.Sentence S)) (p : Pure.Sentence S) :
    ((rooms.{u} theory).obj S).Entails Δ p ↔ ((rooms.{u} Isabelle.HOL.axioms).obj S).Entails Δ p :=
  ⟨(AxiomFamily.consequences_le_iff Pure.inst.{u} S theory Isabelle.HOL.axioms).mpr
    (admitted_eq.{u} S).le Δ p,
    AxiomFamily.entails_mono Pure.inst.{u} S includes⟩

/-- Interpret a Pure proof of a quoted judgment at the given environment. -/
theorem sound {p : Isabelle.HOL.Shallow.Proposition.{u} S Γ}
    (q : Isabelle.HOL.Shallow.Quote S Γ p) {E : Set (Pure.Sentence S)} {H : List Pure.Formula}
    (d : Pure.Derives (theory.obj S ∪ E) Γ H q.formula)
    (M : Model.{u} S.sig) (hE : ∀ φ ∈ E, Pure.Valid (expand M) φ)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) (π : Nat → Prop) (η : BoundEnv M ρ Γ)
    (hH : ∀ f ∈ H, Pure.Holds (expand M) ρ ν π η f) : p M ρ ν π η :=
  (q.holds M ρ ν π η).mp (d.sound (expand M)
    (fun φ h => h.elim (expand_models M φ) (hE φ)) ρ ν π η hH)

theorem conj_eq (p q : Carrier.bool.{u}) : conj p q = Carrier.conj p q :=
  Proofs.conj_eq p q

theorem bool_eq_iff (p q : Carrier.bool.{u}) :
    Carrier.Truth (Carrier.eq Carrier.bool p q) ↔ (Carrier.Truth p ↔ Carrier.Truth q) :=
  (Carrier.truth_eq _ _).trans ⟨fun h => h ▸ Iff.rfl, Carrier.bool_ext⟩

/-- The branch predicate has exactly one solution, even when the two arms coincide. -/
theorem branches_iff (D : Carrier.{u}) (p : Carrier.bool.{u}) (x y z : D) :
    Carrier.Truth (branches D p x y z) ↔ z = if p.down then x else y :=
  Proofs.branches_iff D p x y z

/-- Any interpretation satisfying the_eq_trivial agrees on singleton
predicates. This does not identify The with Eps elsewhere. -/
theorem description_unique (D : Carrier.{u}) (descr : (D → Carrier.bool.{u}) → D)
    (law : ∀ x, descr (fun y => Carrier.eq D y x) = x)
    (P : D → Carrier.bool.{u}) (x : D) (hx : ∀ y, Carrier.Truth (P y) ↔ y = x) :
    descr P = x :=
  (congrArg descr (funext fun y => Carrier.bool_ext ((hx y).trans (Carrier.truth_eq y x).symm))).trans
    (law x)

theorem description_if (D : Carrier.{u}) (descr : (D → Carrier.bool.{u}) → D)
    (law : ∀ x, descr (fun y => Carrier.eq D y x) = x) (p : Carrier.bool.{u}) (x y : D) :
    descr (branches D p x y) = if p.down then x else y :=
  description_unique D descr law _ _ (branches_iff D p x y)

theorem if_eq (D : Carrier.{u}) (p : Carrier.bool.{u}) (x y : D) :
    Carrier.choose D (branches D p x y) = if p.down then x else y :=
  Proofs.if_eq D p x y

section

variable {p q x y : Tm}

theorem typedAnd (hp : HasType sig Γ p .bool) (hq : HasType sig Γ q .bool) :
    HasType sig Γ (andTerm p q) .bool :=
  Proofs.typedAnd hp hq

theorem typedIf (hp : HasType sig Γ p .bool) (hx : HasType sig Γ x A) (hy : HasType sig Γ y A) :
    HasType sig Γ (ifTerm A p x y) A :=
  Proofs.typedIf hp hx hy

variable {M : Model.{u} sig} {ρ : TypeValuation.{u}} {ν : FreeEnv M ρ}
  {η : BoundEnv M ρ Γ} {b c : Carrier.bool.{u}} {s t : Value M ρ A}

theorem evalAnd (hp : Eval M ρ ν η p .bool b) (hq : Eval M ρ ν η q .bool c) :
    Eval M ρ ν η (andTerm p q) .bool (conj b c) :=
  Proofs.evalAnd hp hq

theorem evalIf (hp : Eval M ρ ν η p .bool b) (hx : Eval M ρ ν η x A s) (hy : Eval M ρ ν η y A t) :
    Eval M ρ ν η (ifTerm A p x y) A (if b.down then s else t) :=
  Proofs.evalIf hp hx hy

end

open HOLLight.Shallow (Quote Term)

variable {p q : Term.{u} sig Γ .bool} {x y : Term.{u} sig Γ A}

/-- Isabelle's syntax with the shared HOL conjunction semantics. -/
def andQuote (P : Quote sig Γ .bool p) (Q : Quote sig Γ .bool q) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.conj (p M ρ ν η) (q M ρ ν η)) :=
  ⟨⟨andTerm P.term Q.term, typedAnd P.typing Q.typing⟩, fun M ρ ν η =>
    conj_eq _ _ ▸ evalAnd (P.eval M ρ ν η) (Q.eval M ρ ν η)⟩

def ifQuote (P : Quote sig Γ .bool p) (X : Quote sig Γ A x) (Y : Quote sig Γ A y) :
    Quote sig Γ A (fun M ρ ν η => if (p M ρ ν η).down then x M ρ ν η else y M ρ ν η) :=
  ⟨⟨ifTerm A P.term X.term Y.term, typedIf P.typing X.typing Y.typing⟩, fun M ρ ν η =>
    evalIf (P.eval M ρ ν η) (X.eval M ρ ν η) (Y.eval M ρ ν η)⟩

scoped infix:50 " =ᵢ " => HOLLight.Shallow.Quote.equal
scoped prefix:40 "¬ᵢ " => HOLLight.Shallow.Quote.neg
scoped infixr:35 " ∧ᵢ " => andQuote
scoped infixr:30 " ∨ᵢ " => HOLLight.Shallow.Quote.disj
scoped infixr:25 " ⟶ᵢ " => HOLLight.Shallow.Quote.imp
scoped macro "isa_if% " p:term:max x:term:max y:term:max : term => `(ifQuote $p $x $y)
scoped macro "isa_forall% " wf:term:max b:term:max : term =>
  `(HOLLight.Shallow.Quote.all (HOLLight.Shallow.Quote.lam $wf $b))
scoped macro "isa_exists% " wf:term:max b:term:max : term =>
  `(HOLLight.Shallow.Quote.ex (HOLLight.Shallow.Quote.lam $wf $b))

/-- Pure universal closure and Trueprop of object universal closure agree
pointwise, including underneath surrounding binders. -/
theorem atomize_all {b : Term.{u} S.sig (A :: Γ) .bool}
    (wf : A.WellFormed S.sig.tyOps) (body : Quote _ _ _ b)
    (M : Model.{u} S.sig) (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ)
    (π : Nat → Prop) (η : BoundEnv M ρ Γ) :
    Pure.Holds (expand M) ρ ν π η (.all A (.trueprop body.term)) ↔
      Pure.Holds (expand M) ρ ν π η (.trueprop (.all A (.lam A body.term))) :=
  ((Isabelle.HOL.Shallow.Quote.all wf (.trueprop body)).holds M ρ ν π η).trans
    ((Carrier.truth_all _ _).symm.trans
      ((Isabelle.HOL.Shallow.Quote.trueprop (Quote.all (Quote.lam wf body))).holds M ρ ν π η).symm)

end Silmaril.Logic.Isabelle.HOL.Native
