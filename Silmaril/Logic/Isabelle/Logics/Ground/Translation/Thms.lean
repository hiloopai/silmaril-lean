module

public import Silmaril.Logic.Isabelle.Logics.Ground.Translation.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.Ground.Translation

@[expose] public section

/-! # Relating grounded presentations along translations of native rules -/

namespace Silmaril.Logic.Isabelle.Logics.Ground

open CategoryTheory Institution Silmaril.Consequence
open Institution.Metatheory (ER)

universe u

variable {J K : Type} {D : DerivationSystem J} {E : DerivationSystem K}

variable {a : J ↪ ℕ} {b : K ↪ ℕ}

theorem fromNative_deductive_natural (k : nativeER D ⟶ nativeER E)
    (hc : ∀ j, sentence b (k.sen j) = sentence a j)
    (i : Derivation.Included (axioms D a) (axioms E b)) :
    liftMap.{u} k ≫ (show native.{u} E ⟶ family.obj (axioms E b) from fromNative E b) =
      (show native.{u} D ⟶ family.obj (axioms D a) from fromNative D a) ≫
        i.coHom.toInstCoHom :=
  Proofs.Logic.Isabelle.Logics.Ground.fromNative_deductive_natural k hc i

/-- Both the sentence maps and the model reducts commute. -/
theorem fromNative_natural (h : D.Hom E) (hc : ∀ j, b (h.f j) = a j) :
    nativeMap.{u} h ≫ (show native.{u} E ⟶ family.obj (axioms E b) from fromNative E b) =
      (show native.{u} D ⟶ family.obj (axioms D a) from fromNative D a) ≫
        family.map (homOfLE (axioms_le h hc)) :=
  fromNative_deductive_natural (erMap h) (compatible_sentence h hc)
    (Derivation.included_of_le (axioms_le h hc))

/-- A new closed theorem rules out invertibility of the canonical inclusion. -/
theorem not_isIso_of_new_theorem {i : axioms D a ≤ axioms E b} {j : J} {k : K}
    (he : a j = b k) (hd : ¬ D.derives [] j) (hk : E.derives [] k) :
    ¬ IsIso (family.{u}.map (homOfLE i)) :=
  Proofs.Logic.Isabelle.Logics.Ground.not_isIso_of_new_theorem he hd hk

/-- One signature cannot cover all HOL signatures, whatever the sentence map. -/
theorem not_iso_full (D : DerivationSystem J) (A : Axioms) :
    ¬ Nonempty (native.{u} D ≅ family.obj A) :=
  fun ⟨e⟩ => Proofs.Logic.Isabelle.Logics.Ground.not_iso_full A e

theorem fromNative_not_isIso (D : DerivationSystem J) (code : J ↪ ℕ) :
    ¬ IsIso (show native.{u} D ⟶ family.obj (axioms D code) from fromNative D code) :=
  fun h => not_iso_full D _ ⟨@asIso _ _ _ _ _ h⟩

variable {F : DerivationSystem J}

/-- Rule simulation by entire derivations suffices, even without raw inclusion. -/
theorem included_of_derives_le {S : Institution.Metatheory.HolSig} (q : J → Pure.Sentence S)
    (h : D.derives ≤ F.derives) : Derivation.Included (rules D q) (rules F q) :=
  Proofs.Logic.Isabelle.Logics.Ground.included_of_derives_le h

theorem semanticClosure_le {S : Institution.Metatheory.HolSig} (q : J → Pure.Sentence S)
    (h : D.derives ≤ F.derives) :
    AxiomFamily.semanticClosure Pure.inst.{u} (rules D q) ≤
      AxiomFamily.semanticClosure Pure.inst.{u} (rules F q) :=
  ClosureOperator.closure_min ((Derivation.included_iff_axioms.mp (included_of_derives_le q h)).trans
    (deductiveClosure_le_semanticClosure _)) ((AxiomFamily.semanticClosure Pure.inst.{u}).isClosed_closure _)

/-- With a common injective code, comparison of all Pure consequences at all
signatures is equivalent to comparing native proof trees with arbitrary leaves. -/
theorem semanticClosure_le_iff (code : J ↪ ℕ) :
    AxiomFamily.semanticClosure Pure.inst.{u} (axioms D code) ≤
      AxiomFamily.semanticClosure Pure.inst.{u} (axioms F code) ↔ D.derives ≤ F.derives :=
  ⟨Proofs.Logic.Isabelle.Logics.Ground.derives_le code, semanticClosure_le (sentence code)⟩

theorem included_iff (code : J ↪ ℕ) :
    Derivation.Included (axioms D code) (axioms F code) ↔ D.derives ≤ F.derives :=
  ⟨fun h ps j d => (derives_iff F code ps j).mpr (h.global _ _ _ ((derives_iff D code ps j).mp d)),
   included_of_derives_le (sentence code)⟩

theorem semanticClosure_eq_iff (code : J ↪ ℕ) :
    AxiomFamily.semanticClosure Pure.inst.{u} (axioms D code) =
      AxiomFamily.semanticClosure Pure.inst.{u} (axioms F code) ↔ D.derives = F.derives := by
  rw [le_antisymm_iff, le_antisymm_iff, semanticClosure_le_iff, semanticClosure_le_iff]

/-- Test invertibility of the canonical inclusion without quantifying over Pure models. -/
theorem isIso_iff (i : axioms D a ≤ axioms F a) :
    IsIso (family.{u}.map (homOfLE i)) ↔ D.derives = F.derives :=
  (AxiomFamily.isIso_comorphism_iff Pure.inst.{u} i).trans (semanticClosure_eq_iff a)

end Silmaril.Logic.Isabelle.Logics.Ground
