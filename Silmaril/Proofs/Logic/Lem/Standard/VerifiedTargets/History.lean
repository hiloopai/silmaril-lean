module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Proofs

open Core Directives Development
open Elaboration (World Extension)

variable {u v : World} (e : Extension u v) {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem keep_injective (retain : Selection) (i : Hom F u.frag) (h : ∀ s, Function.Injective (i s)) :
    ∀ s, Function.Injective (keep e i retain s) := by
  induction e generalizing F with
  | id | note | replace => exact h
  | add w k s _ _ =>
    simp only [keep, inputs]
    cases retain k
    · exact fun s => Sum.inl_injective.comp (h s)
    · exact fun s => (h s).sumMap Function.injective_id
  | install => exact fun s => (h s).sumMap Function.injective_id
  | comp f g ih ig => exact ig _ (ih i h)

variable (P : InstallPolicy) (C : Contract u.frag) (N : Interpretation v.frag)

private theorem represents_batch {G H : Fragment} {T : TypeModel} (M : Model (G.sum H))
    (i : Hom F G) (b : Inline.Templates G F n)
    (h : Inline.Represents b (M.reduct Hom.left) (M.reduct (i.comp Hom.left))) :
    Inline.Represents (liftBatch b) M (M.reduct (keepBatch i)) := by
  rintro δ ⟨s, c | c, σ⟩
  · exact (Term.eval_map Hom.left _ δ (b ⟨s, c, σ⟩) _).trans (h δ ⟨s, c, σ⟩)
  · rfl

theorem represents (retain : Selection) (adm : N ∈ (follow P e C).admitted) (i : Hom F u.frag)
    (b : Inline.Templates u.frag F n)
    (h : @Inline.Represents _ _ _ N.types b (N.reduct e.hom).terms (N.reduct (i.comp e.hom)).terms) :
    @Inline.Represents _ _ _ N.types (templates e b retain) N.terms (N.reduct (keep e i retain)).terms := by
  induction e generalizing F with
  | id | note | replace => exact h
  | add w k s t _ =>
    simp only [templates, keep, inputs]
    cases retain k
    · obtain ⟨M, _, rfl⟩ := (define_image (Elaboration.define t) C) ▸ adm
      let _ := M.types
      intro δ r
      exact (Inline.eval_expand M.terms δ h (Inline.definitions (Elaboration.define t) r) _).trans
        (Inline.represents_definitions M.terms (Elaboration.define t) δ r)
    · exact represents_batch (T := N.types) N.terms i b h
  | install => exact represents_batch (T := N.types) N.terms i b h
  | comp f g ih ig =>
    have hM := ((inclusion P g (follow P f C)).reduct ⟨N, adm⟩).property
    change N.reduct (inclusion P g _).hom ∈ (follow P f C).admitted at hM
    rw [inclusion_hom] at hM
    exact ig _ N adm (keep f i retain) (templates f b retain) (ih C (N.reduct g.hom) hM i b h)

/-- With no extra semantic constraints on primitive installations, all
tables can be installed. Keep the type model fixed throughout the fold. -/
theorem expand {T : TypeModel} (i : Hom F u.frag)
    (cover : ∀ I : Model F, ∃ M : Model u.frag, Interpretation.mk T M ∈ C.admitted ∧ M.reduct i = I)
    (I : Model (inputs e F primitivesOnly)) :
    ∃ M : Model v.frag, Interpretation.mk T M ∈ (follow (fun _ => ⟨Set.univ, ∅⟩) e C).admitted ∧
      M.reduct (keep e i primitivesOnly) = I := by
  induction e generalizing F with
  | id | note | replace => exact cover I
  | add w k s t _ =>
    obtain ⟨M, h, eq⟩ := cover I
    exact ⟨(Elaboration.define t).extend M, (define_iff _ _ _).mpr ⟨h, rfl⟩, eq⟩
  | install w p enabled =>
    obtain ⟨M, h, eq⟩ := cover (I.reduct Hom.left)
    refine ⟨M.sum (I.reduct Hom.right), ?_, ?_⟩
    · erw [follow, Contract.admitted_extend, no_laws]
      exact ⟨h, Set.mem_univ _⟩
    · funext s c
      cases c with
      | inl x => exact congrFun (congrFun eq s) x
      | inr _ => rfl
  | comp f g ih ig => exact ig _ _ (ih C i cover) I

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Proofs
