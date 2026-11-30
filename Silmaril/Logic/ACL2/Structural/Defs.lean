module

public import Silmaril.Logic.ACL2.Books.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.Structural

/-- CDR descends only from a cons. -/
def CdrStep (P : Primitives) (child parent : P.Value) : Prop :=
  P.consp parent = true ∧ child = P.cdr parent

/-- An opt-in restriction on models for structural induction and pair reconstruction. -/
structure Laws (P : Primitives) : Prop where
  wellFounded : WellFounded (CdrStep P)
  reconstruct : ∀ x, P.consp x = true → P.cons (P.car x) (P.cdr x) = x

variable {S : Signature} {n : Nat}

def cdrSubstitution (i : Fin n) (j : Fin n) : Term S n :=
  if j = i then .cdr (.var i) else .var j

def atomCase (i : Fin n) : Term S n := .equal (.consp (.var i)) .nil

def consCase (i : Fin n) : Term S n := .equal (.consp (.var i)) .truth

/-- A checked, typed proof certificate. Global sentences hold for every valuation. Local
terms hold only at the current valuation, so only a proof with no locals can be instantiated.
Induction introduces exactly the case test and, in the cons case, the target at the CDR of one
variable. Its subproofs cannot carry outer assumptions across that change of valuation. -/
inductive Proof (Γ : Set (Sentence S)) : {n : Nat} → List (Term S n) → Term S n → Prop
  | global {p : Sentence S} : p ∈ Γ → Proof Γ [] p.term
  | specialize {n m : Nat} {locals : List (Term S m)} {t : Term S n} (s : Fin n → Term S m) :
      Proof Γ [] t → Proof Γ locals (t.subst s)
  | localHyp {n : Nat} {locals : List (Term S n)} {p : Term S n} :
      p ∈ locals → Proof Γ locals p
  | weak {n : Nat} {locals : List (Term S n)} {p : Term S n} (Δ : Set (Sentence S)) :
      ACL2.Derives Δ ⟨n, p⟩ → (∀ q ∈ Δ, Proof Γ [] q.term) → Proof Γ locals p
  | symm {n : Nat} {locals : List (Term S n)} {x y : Term S n} :
      Proof Γ locals (.equal x y) → Proof Γ locals (.equal y x)
  | trans {n : Nat} {locals : List (Term S n)} {x y z : Term S n} :
      Proof Γ locals (.equal x y) → Proof Γ locals (.equal y z) → Proof Γ locals (.equal x z)
  | congr {n m : Nat} {locals : List (Term S m)} (body : Term S n) (lhs rhs : Fin n → Term S m) :
      (∀ i, Proof Γ locals (.equal (lhs i) (rhs i))) →
      Proof Γ locals (.equal (body.subst lhs) (body.subst rhs))
  | eqMp {n : Nat} {locals : List (Term S n)} {p q : Term S n} :
      Proof Γ locals (.equal p q) → Proof Γ locals p → Proof Γ locals q
  | mp {n : Nat} {locals : List (Term S n)} {p q : Term S n} :
      Proof Γ locals (p.implies q) → Proof Γ locals p → Proof Γ locals q
  | impliesIntro {n : Nat} {locals : List (Term S n)} {p q : Term S n} :
      Proof Γ (p :: locals) q → Proof Γ locals (p.implies q)
  | carCdrElim {n : Nat} {locals : List (Term S n)} {x : Term S n} :
      Proof Γ locals (.equal (.consp x) .truth) →
      Proof Γ locals (.equal (.cons (.car x) (.cdr x)) x)
  | cdrInduction {n : Nat} (i : Fin n) (target : Term S n) :
      Proof Γ [atomCase i] target →
      Proof Γ [consCase i, target.subst (cdrSubstitution i)] target →
      Proof Γ [] target

def Derives (Γ : Set (Sentence S)) (p : Sentence S) : Prop := Proof Γ [] p.term

def Presentation.Derives (P : ACL2.Presentation) (Γ : Set (Sentence P.signature))
    (p : Sentence P.signature) : Prop :=
  Structural.Derives (P.equations ∪ Γ) p

namespace World

def Provable (W : ACL2.World) (p : Sentence W.signature) : Prop :=
  Presentation.Derives W.presentation W.theorems p

def Checked (W : ACL2.World) : Prop :=
  ∀ p ∈ W.theorems, Structural.Derives W.presentation.equations p

/-- Record a theorem proved in the structural profile using the existing snapshot format.
Its proof is governed by the structural profile's separate Checked judgment. -/
def addTheorem (W : ACL2.World) (name : Name) (_fresh : W.Fresh name) (p : Sentence W.signature)
    (_proof : Structural.World.Provable W p) : ACL2.World :=
  ⟨W.presentation, fun f => if f = name then some p else W.theoremAt f⟩

end World

/-- Checked theorem events over an already admitted world. Function admission and definition
extensions use the ordinary interfaces. -/
inductive Book : ACL2.World → ACL2.World → Type
  | nil (W : ACL2.World) : Book W W
  | defthm {W U : ACL2.World} {name : Name} (fresh : W.Fresh name)
      (p : Sentence W.signature) (proof : World.Provable W p) :
      Book (World.addTheorem W name fresh p proof) U → Book W U

end Silmaril.Logic.ACL2.Structural
