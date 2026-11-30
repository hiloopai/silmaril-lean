module

public import Silmaril.Logic.Halting.Theory.Connectives.Defs
public import Silmaril.Logic.Halting.Hets.Unsorted.Thms
public import Silmaril.Logic.Institution.Examples.Comorphisms
public import Silmaril.Logic.Modal.Propositional
public import Silmaril.Logic.CommonLogic.ManySorted.Expansion.Thms

/-! # Halting certificates in Hets-associated Silmaril institutions

The propositional theory takes successful concrete witnesses as atomic facts. Its proofs are
finite natural deduction trees. Other nodes below receive certificates in the translated
propositional fragment, via the indicated room corridors. -/

@[expose] public section

namespace Silmaril.Logic.Halting.Hets

open CategoryTheory Institution Institution.Examples
open Silmaril.Logic.CommonLogic

universe v
variable {P : Type}

/-- Positive halting is an atom. Negative halting is its classical negation. -/
def propositionalSentence : Sentence P → PL.Formula P
  | .halts p => .var p
  | .nonhalts p => .imp (.var p) .bot

/-- A fact leaf carries the successful operational witness that licenses it. -/
inductive Fact (C : Computation.{0, v} P) : PL.Formula P → Type v
  | halts (p : P) (witness : C.Witness p) (accepted : C.accepts p witness) : Fact C (.var p)

/-- A proof-relevant natural deduction calculus over the actual propositional sentence syntax. -/
inductive Proof (C : Computation.{0, v} P) : List (PL.Formula P) → PL.Formula P → Type v
  | hyp {Γ p} : p ∈ Γ → Proof C Γ p
  | fact {Γ p} : Fact C p → Proof C Γ p
  | impI {Γ p q} : Proof C (p :: Γ) q → Proof C Γ (.imp p q)
  | impE {Γ p q} : Proof C Γ (.imp p q) → Proof C Γ p → Proof C Γ q
  | botE {Γ p} : Proof C Γ .bot → Proof C Γ p
  | dne {Γ p} : Proof C Γ (.imp (.imp p .bot) .bot) → Proof C Γ p
  | andI {Γ p q} : Proof C Γ p → Proof C Γ q → Proof C Γ (.and p q)
  | andL {Γ p q} : Proof C Γ (.and p q) → Proof C Γ p
  | andR {Γ p q} : Proof C Γ (.and p q) → Proof C Γ q
  | orL {Γ p q} : Proof C Γ p → Proof C Γ (.or p q)
  | orR {Γ p q} : Proof C Γ q → Proof C Γ (.or p q)
  | orE {Γ p q r} : Proof C Γ (.or p q) → Proof C (p :: Γ) r → Proof C (q :: Γ) r → Proof C Γ r

/-- The witness-fact theory in the registered Propositional node. -/
def propositional (C : Computation.{0, v} P) : Theory P (PL.room P) where
  translate := propositionalSentence
  axioms := {p | Nonempty (Fact C p)}
  inference := ⟨Proof C []⟩

/-- The registered propositional theory supplies both Boolean connectives and their rules. -/
def propositionalConnectives (C : Computation.{0, v} P) : (propositional C).Connectives where
  conj := .and
  disj := .or
  sat_conj _ _ _ := Iff.rfl
  sat_disj _ _ _ := Iff.rfl
  conjIntro := Proof.andI
  disjIntroLeft := Proof.orL
  disjIntroRight := Proof.orR

/-- The designated propositional model interprets each atom by operational halting. -/
def propositionalModel (C : Computation.{0, v} P) : PL.Model P := ULift.up C.Halts

/-- The same finite certificates in the registered CASL many-sorted FOL fragment. -/
def caslFOL (C : Computation.{0, v} P) : Theory P (FOL.room (PLtoFOL.sig P)) :=
  (propositional C).map (PLtoFOL.corridor P)

/-- The designated first-order model uses the existing expansion of a valuation. -/
def caslFOLModel (C : Computation.{0, v} P) : FOL.Structure (PLtoFOL.sig P) :=
  PLtoFOL.expansion P C.Halts

/-- The same finite certificates in the registered unsorted FOL relative of CASL. -/
def caslUFOL (C : Computation.{0, v} P) : Theory P (UFOL.room (Unsorted.signature P)) :=
  (propositional C).map (Unsorted.corridor P)

/-- The designated unsorted structure interprets the nullary predicates by operational halting. -/
def caslUFOLModel (C : Computation.{0, v} P) : UFOL.Structure (Unsorted.signature P) :=
  Unsorted.expansion C.Halts

/-- The same finite certificates in the registered pointed Modal institution. -/
def modal (C : Computation.{0, v} P) : Theory P (Modal.institution.obj ⟨P⟩) :=
  (propositional C).map (Modal.propositionalCorridor P)

/-- The designated modal valuation at the sole world. -/
def modalModel (C : Computation.{0, v} P) : Modal.Model ⟨P⟩ where
  World := Unit
  accessible := fun _ _ => False
  valuation := fun p _ => C.Halts p
  point := ()

/-- On the nullary-relation signature, every Common Logic model satisfies the empty operation
closure requirement of the existing FOL comparison. -/
def commonLogicCorridor (P : Type) :
    FOL.room (PLtoFOL.sig P) ⟶ Core.room (ManySorted.signature (PLtoFOL.sig P)) where
  sen := ManySorted.sentence
  mod := ((ManySorted.typed (PLtoFOL.sig P)).lift (𝟭 _)
    (fun _ {_ _ _} o => PEmpty.elim o)) ⋙ ManySorted.models (PLtoFOL.sig P)
  sat M φ := (ManySorted.sentence_holds ⟨M, fun {_ _ _} o => PEmpty.elim o⟩ φ).symm

/-- The same finite certificates in the registered Common Logic core institution. -/
def commonLogic (C : Computation.{0, v} P) :
    Theory P (Core.room (ManySorted.signature (PLtoFOL.sig P))) :=
  (propositional C).map (PLtoFOL.corridor P ≫ commonLogicCorridor P)

/-- The designated Common Logic model is the expansion of the first-order valuation structure. -/
noncomputable def commonLogicModel (C : Computation.{0, v} P) :
    Core.Model (ManySorted.signature (PLtoFOL.sig P)) := ManySorted.Expansion.raw (caslFOLModel C)

end Silmaril.Logic.Halting.Hets
