module

public import Silmaril.SSA.SeparationInstitution.Presentation.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.Presentation

/-! # The triple institution, semantic presentations, and borrowing -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution

open CategoryTheory Silmaril.Logic Silmaril.Logic.Institution

variable {V : Vocabulary} {D : Semantics V} {A B C : Signature V}

theorem Term.eval_subst (f : A ⟶ B) (M : Model D B) (t : Term A) :
    (t.subst f.programs).eval M = t.eval (reduct f M) :=
  Proofs.SSA.SeparationInstitution.eval_subst f M t

theorem reduct_id (M : Model D A) : reduct (𝟙 A) M = M := rfl

theorem reduct_comp (f : A ⟶ B) (g : B ⟶ C) (M : Model D C) :
    reduct (f ≫ g) M = reduct f (reduct g M) :=
  Proofs.SSA.SeparationInstitution.reduct_comp f g M

theorem reductFunctor_id (D : Semantics V) (A : Signature V) :
    reductFunctor D (𝟙 A) = 𝟭 (Model D A) := rfl

theorem reductFunctor_comp (D : Semantics V) (f : A ⟶ B) (g : B ⟶ C) :
    reductFunctor D (f ≫ g) = reductFunctor D g ⋙ reductFunctor D f :=
  Proofs.SSA.SeparationInstitution.reductFunctor_comp D f g

@[simp] theorem Sentence.map_id (p : Sentence A) : p.map (𝟙 A) = p :=
  Proofs.SSA.SeparationInstitution.map_id p

theorem Sentence.map_comp (f : A ⟶ B) (g : B ⟶ C) (p : Sentence A) :
    p.map (f ≫ g) = (p.map f).map g :=
  Proofs.SSA.SeparationInstitution.map_comp f g p

theorem Sentence.satisfaction (f : A ⟶ B) (M : Model D B) (p : Sentence A) :
    (p.map f).Satisfies M ↔ p.Satisfies (reduct f M) :=
  Proofs.SSA.SeparationInstitution.satisfaction f M p

def institution (D : Semantics V) : Signature V ⥤ Room where
  obj A := ⟨Sentence A, Cat.of (Model D A), Sentence.Satisfies⟩
  map f := ⟨Sentence.map f, reductFunctor D f, Sentence.satisfaction f⟩
  map_id A := Room.hom_ext (funext Sentence.map_id) (reductFunctor_id D A)
  map_comp f g := Room.hom_ext (funext (Sentence.map_comp f g)) (reductFunctor_comp D f g)

def inst (D : Semantics V) : Inst := ⟨Signature V, institution D⟩

theorem entails_map (f : A ⟶ B) {H : Set (Sentence A)} {p : Sentence A}
    (h : ((institution D).obj A).Entails H p) :
    ((institution D).obj B).Entails (Sentence.map f '' H) (p.map f) :=
  ((institution D).map f).entails_map h

/-- Every direct judgment, including arbitrary exit-indexed postconditions,
has an exact presentation by atoms and one code name. -/
theorem represents (D : Semantics V) (w : D.World) (c : D.Code w)
    (I : V.Shared → Set (D.resource w).carrier) (P : Set (D.resource w).carrier)
    (Q : V.Exit → Set (D.resource w).carrier) :
    ((institution D).obj (semanticSignature V (D.resource w) Unit)).Sat
      (semanticModel D w (fun _ => c))
      (.triple (fun s => .atom (I s)) (.atom P) (.name ()) (fun x => .atom (Q x))) ↔
        D.valid w c I P Q := Iff.rfl

theorem Model.reduct_namePredicates (M : Model D A) :
    reduct M.namePredicates (semanticModel D M.world M.program) = M := rfl

/-- Checking all translations into semantic predicates and actual code is
both necessary and sufficient for consequence, with arbitrary premises. -/
theorem entails_iff_semantic_models (D : Semantics V) (H : Set (Sentence A)) (p : Sentence A) :
    ((institution D).obj A).Entails H p ↔
      ∀ (w : D.World) (N : Type) (code : N → D.Code w)
        (f : A ⟶ semanticSignature V (D.resource w) N),
        (∀ q ∈ H, (q.map f).Satisfies (semanticModel D w code)) →
          (p.map f).Satisfies (semanticModel D w code) :=
  Proofs.SSA.SeparationInstitution.semantic_models H p

theorem forgetPrograms_natural (D : Semantics V) (f : A ⟶ B) :
    forgetPrograms D B ⋙ Separation.reductFunctor f.predicates =
      reductFunctor D f ⋙ forgetPrograms D A :=
  Proofs.SSA.SeparationInstitution.forgetPrograms_natural D f

/-- Embed separation entailments as sentences of the triple institution. -/
def fromBase (D : Semantics V) : Inst.CoHom Separation.baseInst (inst D) where
  Φ := liftSign V
  ρ.app A := ⟨Sentence.entails (A := (liftSign V).obj A),
    forgetPrograms D ((liftSign V).obj A), fun _ _ => Iff.rfl⟩
  ρ.naturality := by
    intro A B f
    exact Room.hom_ext rfl (forgetPrograms_natural D ((liftSign V).map f))

theorem fromBase_expansive (D : Semantics V) (h : Function.Surjective D.resource) :
    (fromBase D).ModelExpansive :=
  Proofs.SSA.SeparationInstitution.expand_base D h

/-- If every resource can occur, no new entailments about assertions alone
are forced by adding programs. -/
theorem fromBase_entails_iff (D : Semantics V) (h : Function.Surjective D.resource)
    (A : Separation.Signature) (H : Set (Separation.BaseSentence A)) (p : Separation.BaseSentence A) :
    (Separation.baseInstitution.obj A).Entails H p ↔
      ((institution D).obj ((liftSign V).obj A)).Entails (Sentence.entails '' H) (.entails p) :=
  (fromBase D).entails_iff (fromBase_expansive D h) A H p

end Silmaril.SSA.SeparationInstitution
