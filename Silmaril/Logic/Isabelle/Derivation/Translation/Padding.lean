module

public import Silmaril.Logic.Isabelle.Derivation.Translation.Thms

@[expose] public section

/-! # A proof translation for the non-identity comorphism used in the initiality example -/

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory HOLLight Institution Isabelle.Pure
open Institution.Metatheory (HolSig)

universe u

namespace Proof

variable {S : HolSig} {E P : Set (Sentence S)} {Γ : List Ty} {H : List Formula} {p : Formula}

/-- From a proof of `p`, construct a proof of `(p ⇒ p) ⇒ p` in the same context. -/
def pad (d : Proof E P Γ H p) : Proof E P Γ H p.pad :=
  let hp := d.derives.wellFormed
  .impE (.impI hp (.impI ⟨hp, hp⟩ (.hyp hp (.tail _ (.head _))))) d

def unpad (d : Proof E P Γ H p.pad) : Proof E P Γ H p :=
  let hp := d.derives.wellFormed.2
  .impE d (.impI hp (.hyp hp (.head _)))

end Proof

/-- Translate global premises by the same map as the conclusion. Recover each
original premise by implication elimination before replaying the tree. -/
def liftPadding (A : Axioms) : Presented.mk.{u} A ⟶ Presented.mk.{u} A where
  syn :=
    { ax x := { x with premises := Sentence.pad '' x.premises }
      c := Formula.pad
      map x _ d := Proof.pad (Proof.bind (le_refl x.sig) Proof.extra
        (fun φ hp => Proof.unpad (.premise φ.pad (Set.mem_image_of_mem Sentence.pad hp))) d) }
  sem := padding A
  context_eq _ _ := rfl
  formula_eq _ _ := rfl

/-- A parameter becomes an implication, which no renaming of parameters can do. -/
theorem liftPadding_param (A : Axioms) (n m : Nat) :
    (liftPadding.{u} A).syn.c (.param n) ≠ .param m :=
  fun h => Formula.noConfusion h

end Silmaril.Logic.Isabelle.Derivation
