module

public import Silmaril.Logic.Isabelle.Logics.Ground.Translation.Defs

public section

/-! # Relating grounded presentations along translations of native rules -/

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Ground

open Silmaril.Logic Isabelle Logics.Ground

open CategoryTheory Institution Silmaril.Consequence
open Institution.Metatheory (ER)

universe u

variable {J K : Type} {D : DerivationSystem J} {E : DerivationSystem K}

variable {a : J ↪ ℕ} {b : K ↪ ℕ}

/-- Both the sentence maps and the model reducts commute. -/
theorem fromNative_deductive_natural (k : nativeER D ⟶ nativeER E)
    (hc : ∀ j, sentence b (k.sen j) = sentence a j)
    (i : Derivation.Included (axioms D a) (axioms E b)) :
    liftMap.{u} k ≫ (show native.{u} E ⟶ family.obj (axioms E b) from fromNative E b) =
      (show native.{u} D ⟶ family.obj (axioms D a) from fromNative D a) ≫
        i.coHom.toInstCoHom := by
  refine Inst.CoHom.ext (by rfl) ?_
  apply NatTrans.ext
  funext S
  refine Room.hom_ext (funext hc) ?_
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ =>
    Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)
  intro M
  apply congrArg (fun X : Syntactic.Theory (nativeER D) => Discrete.mk (ULift.up X))
  apply Syntactic.Theory.ext
  exact Set.ext fun j => iff_of_eq (congrArg (Pure.Valid M.obj.as) (hc j))

/-- A new closed theorem rules out invertibility of the canonical inclusion. -/
theorem not_isIso_of_new_theorem {i : axioms D a ≤ axioms E b} {j : J} {k : K}
    (he : a j = b k) (hd : ¬ D.derives [] j) (hk : E.derives [] k) :
    ¬ IsIso (family.{u}.map (homOfLE i)) := by
  intro e
  have t := (AxiomFamily.isIso_comorphism_iff Pure.inst.{u} i).mp e
  have p : sentence a j = sentence b k := Subtype.ext (by simp only [sentence, he])
  exact hd ((mem_semanticClosure.{u} D a j).mp (p.symm ▸ t.symm.le signature
    ((mem_semanticClosure.{u} E b k).mpr hk)))

section Order

open Institution.Metatheory (HolSig)

variable {F : DerivationSystem J} {S : HolSig} {quote : J → Pure.Sentence S}

theorem included_of_derives_le (h : D.derives ≤ F.derives) :
    Derivation.Included (rules D quote) (rules F quote) := by
  apply Derivation.included_of_axioms
  rintro T φ ⟨k, r, ps, j, hr, e⟩
  have hd := (Derivation.mem_closure (rules F quote) S _).mpr
    (derive_clause (a := quote) (h ps j (instance_derives hr)))
  have eq : φ = Pure.Sentence.map k (clause quote ps j) := Subtype.ext e
  exact eq.symm ▸ (Derivation.closure (rules F quote)).map (homOfLE k) hd

theorem derives_le (code : J ↪ ℕ) (h :
    AxiomFamily.semanticClosure Pure.inst.{u} (axioms D code) ≤
      AxiomFamily.semanticClosure Pure.inst.{u} (axioms F code)) : D.derives ≤ F.derives := by
  intro ps j d
  let X := {p | p ∈ ps}
  have hd := (entails_iff.{u} D code X j).mp ⟨ps, fun _ hp => hp, d⟩
  have he := (AxiomFamily.generatedTheory_le_iff_entails Pure.inst.{u} signature
    (axioms D code) (axioms F code)).mp (h signature) _ _ hd
  exact (Structural.onSet_list F.derives_closed.weak ps j).mp ((entails_iff.{u} F code X j).mpr he)

/-- Even a different choice of comorphism could not yield an isomorphism. -/
theorem not_iso_full (A : Axioms) (e : native.{u} D ≅ family.obj A) : False := by
  let : Category.{0} (family.{u}.obj A).Sign := (family.{u}.obj A).cat
  let S : HolSig := ⟨⟨[], []⟩⟩
  have rt (T : HolSig) : e.hom.Φ.obj (e.inv.Φ.obj T) = T :=
    congrArg (fun f : family.{u}.obj A ⟶ family.obj A => f.Φ.obj T) e.inv_hom_id
  have eq : e.inv.Φ.obj S = e.inv.Φ.obj signature :=
    Subsingleton.elim (α := Discrete Unit) _ _
  have bad : S = signature := (rt S).symm.trans ((congrArg e.hom.Φ.obj eq).trans (rt signature))
  cases congrArg (fun T : HolSig => T.sig.consts.length) bad

end Order

end Silmaril.Proofs.Logic.Isabelle.Logics.Ground
