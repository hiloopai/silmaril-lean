module

public import Silmaril.Logic.Institution.AxiomFamily.Lattice.Defs
import Silmaril.Proofs.Logic.Institution.AxiomFamily.Lattice.Closure

@[expose] public section

/-! # Axiom inclusion and semantic consequence

See [the guide](../../../../../docs/projects/logic/axiom-lattices.md) for the
distinction between intersections of presentations and intersections of theories. -/

namespace Silmaril.Logic.Institution.AxiomFamily

open CategoryTheory

universe u v w m n

variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Room.{w, m, n}) (S : Sign)
  {ι : Sort*} (F : ι → AxiomFamily I) (A B : AxiomFamily I)

theorem le_iff_declarations :
    A ≤ B ↔ ∀ T, declarations I T A ⊆ declarations I T B :=
  Subfunctor.le_def A B

theorem generatedTheory_mono : Monotone (generatedTheory I S) :=
  OrderHomClass.monotone _

/-- Factor the original functor on both objects and arrows through the inclusion lattice
of theories at this signature. -/
theorem atSignature_eq :
    atSignature I S =
      (generatedTheory_mono I S).functor ⋙ Theory.Fiber.inclusion I S ⋙ Theory.institution I :=
  rfl

/-- The signature maps of the extension act on the closed sets used by the fiber. -/
theorem generatedTheory_val :
    (generatedTheory I S A).val = (semanticClosure I A).obj S := rfl

theorem generatedTheory_iInf_le :
    generatedTheory I S (⨅ i, F i) ≤ ⨅ i, generatedTheory I S (F i) :=
  le_iInf fun i => generatedTheory_mono I S (iInf_le F i)

theorem generatedTheory_iInf_of_closed (hc : ∀ i, (I.obj S).IsClosed ((F i).obj S)) :
    generatedTheory I S (⨅ i, F i) = ⨅ i, generatedTheory I S (F i) := by
  refine le_antisymm (generatedTheory_iInf_le I S F) fun _ hp =>
    (I.obj S).subset_closure ((⨅ i, F i).obj S) ?_
  rw [Subfunctor.iInf_obj]
  exact Set.mem_iInter.mpr fun i => (hc i).le (iInf_le (fun j => generatedTheory I S (F j)) i hp)

/-- Base models are compared by reverse inclusion. This detects the order on
generated theories, even for incomparable presentations. -/
theorem generatedTheory_le_iff :
    generatedTheory I S A ≤ generatedTheory I S B ↔ admitted I S B ⊆ admitted I S A :=
  ⟨fun h M hM _ hφ => h ((I.obj S).subset_closure _ hφ) M hM,
   fun h => (I.obj S).theoryOf_antitone h⟩

theorem generatedTheory_eq_iff :
    generatedTheory I S A = generatedTheory I S B ↔ admitted I S A = admitted I S B := by
  rw [le_antisymm_iff, le_antisymm_iff, generatedTheory_le_iff, generatedTheory_le_iff, and_comm]

theorem semanticClosure_le_iff :
    semanticClosure I A ≤ semanticClosure I B ↔ ∀ T, admitted I T B ⊆ admitted I T A :=
  forall_congr' fun T => generatedTheory_le_iff I T A B

theorem semanticClosure_eq_iff :
    semanticClosure I A = semanticClosure I B ↔ ∀ T, admitted I T A = admitted I T B := by
  simp only [le_antisymm_iff, semanticClosure_le_iff, forall_and]
  exact and_comm

/-- Intersections of semantically closed families need no further closure. -/
theorem closed_iInf (G : ι → (semanticClosure I).Closeds) :
    (⨅ i, G i).val = ⨅ i, (G i).val :=
  (semanticClosure I).gi.gc.u_iInf

/-- A union of closed families may need semantic closure. -/
theorem closed_iSup (G : ι → (semanticClosure I).Closeds) :
    (⨆ i, G i) = (semanticClosure I).toCloseds (⨆ i, (G i).val) :=
  ((semanticClosure I).gi.l_iSup_u G).symm

@[simp] theorem admitted_semanticClosure : admitted I S (semanticClosure I A) = admitted I S A :=
  (I.obj S).modelsOf_closure _

@[simp] theorem admitted_bot : admitted I S ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ h => h.elim

@[simp] theorem admitted_sup : admitted I S (A ⊔ B) = admitted I S A ∩ admitted I S B :=
  (I.obj S).modelsOf_union _ _

@[simp] theorem admitted_iSup : admitted I S (⨆ i, F i) = ⋂ i, admitted I S (F i) := by
  unfold admitted
  rw [Subfunctor.iSup_obj]
  exact (I.obj S).galoisConnection.l_iSup

theorem iUnion_admitted_subset : (⋃ i, admitted I S (F i)) ⊆ admitted I S (⨅ i, F i) :=
  Set.iUnion_subset fun i => admitted_antitone I S (iInf_le F i)

/-- For closed inputs the meet admits the model-theoretic closure of the union. -/
theorem admitted_iInf_of_closed (hc : ∀ i, (I.obj S).IsClosed ((F i).obj S)) :
    admitted I S (⨅ i, F i) = (I.obj S).modelsOf ((I.obj S).theoryOf (⋃ i, admitted I S (F i))) := by
  rw [admitted, Subfunctor.iInf_obj]
  exact congrArg (I.obj S).modelsOf
    ((iInf_congr fun i => (hc i).symm).trans (I.obj S).galoisConnection.u_iInf.symm)

/-- Under the model identification, restriction is the repository's admission reduct. -/
theorem modelEquiv_restrict {A B : AxiomFamily I} (h : A ≤ B)
    (M : ((institution I B).obj S).Mod) :
    modelEquiv I S A ((component I S h).mod.obj M) =
      Admission.reduct (admitted_antitone I S h) (modelEquiv I S B M) :=
  Subtype.ext (congrArg (fun f => f.obj M) (restrict_forget I S h))

/-- Premises contribute another join in the same theory fiber. -/
theorem entails_iff_mem_sup (Γ : Set (I.obj S).Sen) (φ : (I.obj S).Sen) :
    ((institution I A).obj S).Entails Γ φ ↔
      φ ∈ (generatedTheory I S A ⊔ Theory.Fiber.ofAxioms Γ).val := by
  rw [entails_iff]
  exact iff_of_eq (congrArg (fun T : Theory.Fiber I S => φ ∈ T.val)
    (I.obj S).closureOperator.gi.gc.l_sup)

theorem entails_empty_iff (φ : (I.obj S).Sen) :
    ((institution I A).obj S).Entails ∅ φ ↔ φ ∈ (generatedTheory I S A).val :=
  (entails_iff_mem_sup I S A ∅ φ).trans
    (iff_of_eq (congrArg (fun T : Theory.Fiber I S => φ ∈ T.val) (sup_bot_eq _)))

theorem generatedTheory_le_iff_entails :
    generatedTheory I S A ≤ generatedTheory I S B ↔
      ∀ (Γ : Set (I.obj S).Sen) (φ : (I.obj S).Sen),
        ((institution I A).obj S).Entails Γ φ → ((institution I B).obj S).Entails Γ φ :=
  ⟨fun h Γ φ d => (entails_iff_mem_sup I S B Γ φ).mpr
      (sup_le_sup_right h (Theory.Fiber.ofAxioms Γ) ((entails_iff_mem_sup I S A Γ φ).mp d)),
   fun h φ hp => (entails_empty_iff I S B φ).mp (h ∅ φ ((entails_empty_iff I S A φ).mpr hp))⟩

theorem entails_mono {A B : AxiomFamily I} (h : A ≤ B) {Γ : Set (I.obj S).Sen}
    {φ : (I.obj S).Sen} (d : ((institution I A).obj S).Entails Γ φ) :
    ((institution I B).obj S).Entails Γ φ :=
  (generatedTheory_le_iff_entails I S A B).mp (generatedTheory_mono I S h) Γ φ d

/-- Equality of the room functors, including their maps along changes of signature. -/
theorem institution_eq_of_semanticClosure_eq (h : semanticClosure I A = semanticClosure I B) :
    institution I A = institution I B :=
  Proofs.Logic.Institution.AxiomFamily.institution_eq_of_semanticClosure_eq I A B h

theorem isIso_component {A B : AxiomFamily I} (h : A ≤ B)
    (e : generatedTheory I S A = generatedTheory I S B) :
    IsIso (component I S h) := by
  have := homOfLE_isIso_of_eq (generatedTheory_mono I S h) e
  exact (Theory.Fiber.inclusion I S ⋙ Theory.institution I).map_isIso
    (homOfLE (generatedTheory_mono I S h))

/-- If the extra axioms already follow semantically, the canonical arrow is invertible. -/
theorem isIso_comorphism {A B : AxiomFamily I} (h : A ≤ B)
    (e : semanticClosure I A = semanticClosure I B) : IsIso (comorphism I h) :=
  Proofs.Logic.Institution.AxiomFamily.isIso_comorphism I h fun T =>
    isIso_component I T h (Subtype.ext (congrArg (fun D : AxiomFamily I => D.obj T) e))

/-- The extension functor factors up to natural isomorphism through the lattice
of closed families. The two monotone maps take closure and forget closedness. -/
noncomputable def familyClosureIso :
    family I ≅ (semanticClosure I).gi.gc.monotone_l.functor ⋙
      (semanticClosure I).gi.gc.monotone_u.functor ⋙ family I :=
  NatIso.ofComponents (fun A =>
    let f := comorphism I ((semanticClosure I).le_closure A)
    haveI : IsIso f := isIso_comorphism I _ ((semanticClosure I).idempotent A).symm
    show extension I A ≅ extension I (semanticClosure I A) from asIso f)
    (fun {A B} f => ((family I).map_comp f (homOfLE ((semanticClosure I).le_closure B))).symm.trans
      ((family I).map_comp (homOfLE ((semanticClosure I).le_closure A))
        (homOfLE ((semanticClosure I).monotone f.le))))

theorem familyClosureIso_hom_app :
    (familyClosureIso I).hom.app A = comorphism I ((semanticClosure I).le_closure A) := rfl

end Silmaril.Logic.Institution.AxiomFamily
