module

public import Silmaril.SSA.SeparationInstitution.Presentation.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution

open CategoryTheory Silmaril.Logic Silmaril.SSA.SeparationInstitution

variable {V : Vocabulary} {D : Semantics V} {A B C : Signature V}

theorem eval_subst (f : A ⟶ B) (M : Model D B) (t : Term A) :
    (t.subst f.programs).eval M = t.eval (reduct f M) := by
  induction t with
  | name => rfl
  | const => rfl
  | app b _ _ hx hy => exact congrArg₂ (D.app M.world b) hx hy

theorem reduct_comp (f : A ⟶ B) (g : B ⟶ C) (M : Model D C) :
    reduct (f ≫ g) M = reduct f (reduct g M) := by
  exact congrArg (Model.mk M.world (M.atom ∘ g.predicates ∘ f.predicates))
    (funext fun n => eval_subst g M (f.programs n))

theorem reductFunctor_comp (D : Semantics V) (f : A ⟶ B) (g : B ⟶ C) :
    reductFunctor D (f ≫ g) = reductFunctor D g ⋙ reductFunctor D f := by
  apply Functor.ext (reduct_comp f g)

theorem map_id (p : Sentence A) : p.map (𝟙 A) = p := by
  cases p with
  | entails e => exact congrArg Sentence.entails e.map_id
  | triple i p t q =>
    change Sentence.triple (fun s => (i s).map (𝟙 _)) (p.map (𝟙 _))
      (t.subst Term.name) (fun x => (q x).map (𝟙 _)) = _
    simp only [Separation.Assertion.map_id, Term.subst_id]

theorem map_comp (f : A ⟶ B) (g : B ⟶ C) (p : Sentence A) :
    p.map (f ≫ g) = (p.map f).map g := by
  cases p with
  | entails e => exact congrArg Sentence.entails (e.map_comp f.predicates g.predicates)
  | triple i p t q =>
    change Sentence.triple (fun s => (i s).map (f.predicates ≫ g.predicates))
      (p.map (f.predicates ≫ g.predicates)) (t.subst (fun n => (f.programs n).subst g.programs))
      (fun x => (q x).map (f.predicates ≫ g.predicates)) = _
    simp only [Separation.Assertion.map_comp, Term.subst_comp, Sentence.map]

theorem satisfaction (f : A ⟶ B) (M : Model D B) (p : Sentence A) :
    (p.map f).Satisfies M ↔ p.Satisfies (reduct f M) := by
  cases p with
  | entails e => exact e.satisfaction f.predicates M.base
  | triple =>
    simp only [Sentence.map, Sentence.Satisfies, eval_subst, Separation.Assertion.denote_map]
    rfl

theorem forgetPrograms_natural (D : Semantics V) (f : A ⟶ B) :
    forgetPrograms D B ⋙ Separation.reductFunctor f.predicates =
      reductFunctor D f ⋙ forgetPrograms D A := by
  refine Functor.hext (fun _ => rfl) ?_
  rintro M N ⟨rfl⟩
  rfl

theorem semantic_models (H : Set (Sentence A)) (p : Sentence A) :
    (∀ M : Model D A, (∀ q ∈ H, q.Satisfies M) → p.Satisfies M) ↔
      ∀ (w : D.World) (N : Type) (code : N → D.Code w)
        (f : A ⟶ semanticSignature V (D.resource w) N),
        (∀ q ∈ H, (q.map f).Satisfies (semanticModel D w code)) →
          (p.map f).Satisfies (semanticModel D w code) := by
  constructor
  · intro h w N code f hs
    let M := semanticModel D w code
    exact (satisfaction f M p).mpr (h (reduct f M) fun q hq =>
      (satisfaction f M q).mp (hs q hq))
  · intro h M hs
    let T := semanticModel D M.world M.program
    let f := M.namePredicates
    exact (satisfaction f T p).mp (h M.world A.Name M.program f fun q hq =>
      (satisfaction f T q).mpr (hs q hq))

theorem expand_base (D : Semantics V) (h : Function.Surjective D.resource)
    (A : Separation.Signature) (M : Separation.Model A) :
    ∃ N : Model D ((liftSign V).obj A), N.base = M := by
  obtain ⟨R, atom⟩ := M
  obtain ⟨w, rfl⟩ := h R
  exact ⟨⟨w, atom, Empty.elim⟩, rfl⟩

end Silmaril.Proofs.SSA.SeparationInstitution
