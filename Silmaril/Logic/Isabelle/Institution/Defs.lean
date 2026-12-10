module

public import Silmaril.Logic.Isabelle.Pure.Thms
public import Silmaril.Logic.Institution.AxiomFamily.Thms
public import Silmaril.Logic.Institution.Metatheory.HOL

@[expose] public section

/-! # Isabelle object logics presented by Pure sentences -/

namespace Silmaril.Logic.Isabelle

open CategoryTheory HOLLight Institution
open Institution.Metatheory (HolSig)

universe u

/-- Axiom families depend only on the sentence syntax, independently of the model universe. -/
abbrev Axioms := AxiomFamily Pure.inst.{0}

/-- Every inclusion of axiom families induces an institution comorphism. -/
abbrev family : Axioms ⥤ CoIns.{0, 0, 0, u + 1, u + 1} :=
  AxiomFamily.family Pure.inst.{u}

/-- The room functor of a single family. -/
abbrev rooms (A : Axioms) : HolSig ⥤ Room.{0, u + 1, u + 1} :=
  AxiomFamily.institution Pure.inst.{u} A

/-- No object rules. Every interpretation of the judgment is allowed. -/
abbrev pure := AxiomFamily.extension Pure.inst.{u} ⊥

/-- Extend the base deduction system with the family's axioms. Premises of
institutional consequence are global. Local assumptions live inside a formula. -/
def logic (A : Axioms) : Metatheory.LogicalSystem.{0, 0, 0, u + 1, u + 1} HolSig where
  I := rooms A
  Derives S Γ φ := Pure.Derives (A.obj S ∪ Γ) [] [] φ.val
  refl _ φ := .extra φ (.inr (Set.mem_singleton φ))
  mono S {_ _ _} h d := d.map_cut (le_refl S) fun φ hm =>
    .extra φ (hm.imp_right (fun hx => h hx))
  trans S {_ _ _} hs d := d.map_cut (le_refl S) fun φ hm =>
    hm.elim (fun ha => .extra φ (.inl ha))
      (fun h => h.elim (fun hg => .extra φ (.inr hg)) (hs φ))
  map_derives {_ _} σ {_ _} d := d.map_cut σ.le fun φ hm =>
    .extra (Pure.Sentence.map σ.le φ) (hm.imp (fun ha => A.map σ ha) (fun hg => ⟨φ, hg, rfl⟩))

/-- A signature-independent syntactic predicate generates a family by taking its
well-typed instances at each signature. -/
def instances (P : Pure.Formula → Prop) : Axioms where
  obj S := {φ : Pure.Sentence S | P φ.val}
  map _ _ hp := hp

def Pure.Formula.pad (p : Pure.Formula) : Pure.Formula := .imp (.imp p p) p

/-- A syntactically different, truth-preserving translation of every sentence. -/
def Pure.Sentence.pad {S : HolSig} (p : Pure.Sentence S) : Pure.Sentence S :=
  ⟨p.val.pad, ⟨p.property, p.property⟩, p.property⟩

/-- A second endomorphism at every presentation. The model functor is the identity. -/
def padding (A : Axioms) :
    AxiomFamily.extension Pure.inst.{u} A ⟶ AxiomFamily.extension Pure.inst.{u} A where
  Φ := 𝟭 HolSig
  ρ :=
    { app _ :=
        { sen := Pure.Sentence.pad
          mod := 𝟭 _
          sat _ _ := ⟨fun h ρ ν π => h ρ ν π id, fun h ρ ν π _ => h ρ ν π⟩ }
      naturality _ _ _ := Room.hom_ext rfl rfl }

namespace HOL

open Silmaril.Logic.Isabelle.Pure (Formula)

/-- Four rule schemas from Isabelle's `src/HOL/HOL.thy`. Object implication
and equality here use the existing HOL term encodings. -/
inductive Rule : Formula → Prop where
  | refl (A : Ty) (t : Tm) : Rule (.trueprop (Tm.equal A t t))
  | eqReflection (A : Ty) (s t : Tm) :
      Rule (.imp (.trueprop (Tm.equal A s t)) (.eq A s t))
  | impI (p q : Tm) :
      Rule (.imp (.imp (.trueprop p) (.trueprop q)) (.trueprop (Tm.imp p q)))
  | mp (p q : Tm) :
      Rule (.imp (.trueprop (Tm.imp p q)) (.imp (.trueprop p) (.trueprop q)))

/-- Well-typed instances of the four schemas. -/
def axioms : Axioms := instances Rule

/-- Reflexivity for the identity on Booleans, the object encoding of truth. -/
def truthTest (S : HolSig) : Pure.Sentence S :=
  ⟨.trueprop Tm.truth, HasType.truth⟩

/-- Object equality of true and false implies their Pure equality. -/
def reflectionTest (S : HolSig) : Pure.Sentence S :=
  ⟨.imp (.trueprop (Tm.equal .bool Tm.truth Tm.falsity)) (.eq .bool Tm.truth Tm.falsity),
    HasType.equal trivial HasType.truth HasType.falsity, HasType.truth, HasType.falsity⟩

abbrev inst := AxiomFamily.extension Pure.inst.{u} axioms

/-- The identity on signatures and sentences, with restriction of models. -/
def fromPure : pure.{u} ⟶ inst.{u} := family.map (homOfLE bot_le)

/-- Expand a standard object model by interpreting the judgment as Boolean truth. -/
def expand {S : HolSig} (M : HOLLight.Model.{u} S.sig) : Pure.Model.{u} S :=
  ⟨M, Carrier.Truth⟩

/-- A sequent is a single meta-proposition. Its hypotheses and conclusion
must be evaluated at the same valuation. -/
def chain : List Tm → Tm → Formula
  | [], p => .trueprop p
  | q :: qs, p => .imp (.trueprop q) (chain qs p)

end HOL
end Silmaril.Logic.Isabelle
