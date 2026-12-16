module

public import Silmaril.SSA.AssertionPowerset.Specialization.Thms

/-! # A refined equality calculus for Krishnaswami's λ_lab (§4)

Equational derivations retain syntax, the precondition and the common
refinement of the stoup. Primitive and signature-specific equations
are supplied as schemas on typed terms. The extensionality rule of
§5.4 is a separate, optional extension.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

open _root_.SSA SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H : Type u} [SepAlg H] {S : Sig} (C : Spec H S)

abbrev Schemas := ∀ {L : S.LTy}, C.Point L → C.Point L → Set H → Prop

/-- I3 and I4 are obligations on the chosen instruction and region equations. -/
def Models (G : C.Schemas) : Prop :=
  ∀ {L} (p q : C.Point L) F, G p q F → Agree F p.eval.1 q.eval.1

def noSchemas : C.Schemas := fun _ _ _ => False

/-- Transport back edges through a possibly effectful change of loop state. -/
def back {Γ : Ctx S} {K M N : S.LTy} (h : Lbl S Γ N M) : Lbl S Γ (.prod K N) (.prod K M) :=
  .pair (.fst .stoup) (h.ssubst (.snd .stoup))

/-- Framing a signature axiom must be allowed at the leaf for frame elimination.
The `schema` rule types both endpoints at the actual precondition. -/
inductive EqDer (G : C.Schemas) (ext frames : Bool) :
    {L : S.LTy} → C.Point L → C.Point L → Set H → Post H (C.Exit L) → Prop
  | refl {L U Q} {p : C.Point L} : p.der U Q → EqDer G ext frames p p U Q
  | symm {L U Q} {p q : C.Point L} :
      EqDer G ext frames p q U Q → EqDer G ext frames q p U Q
  | trans {L U Q} {p q r : C.Point L} :
      EqDer G ext frames p q U Q → EqDer G ext frames q r U Q → EqDer G ext frames p r U Q
  | step {L U Q} {p q : C.Point L} : Step p q → p.der U Q → EqDer G ext frames p q U Q
  | schema {L U Q F} {p q : C.Point L} :
      G p q F → U ⊆ star F Set.univ → p.der U Q → q.der U Q → EqDer G ext frames p q U Q
  | op {Γ L γ Q f} {v v' : Tm S .pure Γ (S.esrc f)} {r r' : Reg S (S.etrg f :: Γ) L}
      (e : (C.contract f (C.interp.interpP v γ)).Ghost) (F : Set H) :
      C.interp.interpP v γ = C.interp.interpP v' γ →
      (∀ x, EqDer G ext frames ⟨r, (γ, x), .unit⟩ ⟨r', (γ, x), .unit⟩
        (star ((C.contract f _).post e x) F) Q) →
      EqDer G ext frames ⟨.op f v r, γ, .unit⟩ ⟨.op f v' r', γ, .unit⟩
        (star ((C.contract f _).pre e) F) Q
  | slet {Γ L M P γ x U Q} {s s' : Lbl S Γ L M} {t t' : LTm S Γ M P} (K : Post H (C.Exit M)) :
      EqDer G ext frames ⟨t, γ, x⟩ ⟨t', γ, x⟩ U K →
      (∀ y, EqDer G ext frames ⟨s, γ, y⟩ ⟨s', γ, y⟩ (K y) Q) →
      EqDer G ext frames ⟨.slet s t, γ, x⟩ ⟨.slet s' t', γ, x⟩ U Q
  | fix {Γ L M N γ x Q} {s s' : Lbl S Γ L M} {t t' : Lbl S Γ (.prod M N) N}
      (K : Post H (C.Exit M)) (I : Post H (C.Exit N)) :
      (∀ y, EqDer G ext frames ⟨s, γ, y⟩ ⟨s', γ, y⟩ (K y) Q) →
      (∀ a, EqDer G ext frames ⟨t, γ, a⟩ ⟨t', γ, a⟩ (I a) (Sum.elim K I)) →
      EqDer G ext frames ⟨.fix s t, γ, x⟩ ⟨.fix s' t', γ, x⟩ (I x) Q
  | sim {Γ L E M N γ x Q} {s : Lbl S Γ L E} {t : Lbl S Γ (.prod E M) M}
      {d : Lbl S Γ (.prod E N) N} {h : Lbl S Γ N M}
      (K : Post H (C.Exit E)) (I : Post H (C.Exit M)) (J : Post H (C.Exit N)) :
      (∀ y, C.Der false s γ y (K y) Q) →
      (∀ a, C.Der false t γ a (I a) (Sum.elim K I)) →
      (∀ b, C.Der false d γ b (J b) (Sum.elim K J)) →
      (∀ a, C.Der false h γ a (I a) J) →
      (∀ a, EqDer G ext frames ⟨t.ssubst (back h), γ, a⟩ ⟨h.ssubst d, γ, a⟩
        (I a) (Sum.elim K J)) →
      EqDer G ext frames ⟨.fix s t, γ, x⟩ ⟨h.ssubst (.fix s d), γ, x⟩ (I x) Q
  | conseq {L U V Q R} {p q : C.Point L} :
      EqDer G ext frames p q U Q → V ⊆ U → Q ≤ R → EqDer G ext frames p q V R
  | cover {L U Q} {p q : C.Point L} :
      (∀ a ∈ U, EqDer G ext frames p q {a} Q) → EqDer G ext frames p q U Q
  | frame {L U Q} {p q : C.Point L} (F : Set H) :
      frames = true → EqDer G ext frames p q U Q →
      EqDer G ext frames p q (star U F) (fun x => star (Q x) F)
  | test {L U Q} {p q : C.Point L} :
      ext = true → p.der U Q → q.der U Q →
      (∀ w ∈ star U Set.univ, ∀ v : C.Exit L × H,
        Catastrophic.wp (· ≠ v) (p.eval.1 w) ↔ Catastrophic.wp (· ≠ v) (q.eval.1 w)) →
      EqDer G ext frames p q U Q

variable {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

/-- Equality of label terms or regions in the full predicate meta-logic. -/
def Proves (G : C.Schemas) (ext : Bool) (t s : LTm S Γ L P)
    (U : C.Refine Γ P) (Q : C.Refine Γ (.lab L)) : Prop :=
  ∀ γ x, C.EqDer G ext true ⟨t, γ, x⟩ ⟨s, γ, x⟩ (U γ x) (Q γ)

def Equivalent (t s : LTm S Γ L P) (U : C.Refine Γ P) (Q : C.Refine Γ (.lab L)) : Prop :=
  ∀ γ x, Equal (U γ x) (C.run t γ x) (C.run s γ x) (Q γ)

end Silmaril.SSA.AssertionPowerset.Spec
