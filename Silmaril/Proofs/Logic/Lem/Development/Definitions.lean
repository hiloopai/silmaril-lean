module

public import Silmaril.Logic.Lem.Development.Definitions.Defs

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core

variable {F G : Fragment} (ds : Definitions F G)

theorem body_equation_iff (M : Interpretation F) {s : Scheme} (c : F.Const s)
    (t : Elaboration.Body F s) :
    letI := M.types
    Lem.ToHOL.family.holds M (Lem.ToHOL.equation (Indreln.Binders.global c) t) ↔
      ∀ δ, M.terms s c δ = t.value M.terms δ := by
  let _ := M.types
  rw [Lem.ToHOL.equation_holds_iff]
  have name (δ : TyEnv s.arity) (ξ : Env δ (Fin.elim0 : Ctx s.arity 0)) :
      (Indreln.Binders.global c).eval M.terms δ ξ = M.terms s c δ :=
    eq_of_heq ((Ref.mk s c Ty.param).eval_term s.body.subst_id M.terms δ ξ)
  simp only [name]
  exact ⟨fun h δ => h δ (fun i => i.elim0), fun h δ ξ =>
    (h δ).trans (congrArg (t.eval M.terms δ) (funext fun i => i.elim0))⟩

theorem definition_iff (N : Interpretation (F.sum G)) (s : Scheme) (c : G.Const s) :
    letI := N.types
    Lem.ToHOL.family.holds N (definition ds s c) ↔
      N.terms s (.inr c) = ds.model (N.terms.reduct Hom.left) s c := by
  let _ := N.types
  refine (body_equation_iff N (s := s) (.inr c) ((ds s c).map Hom.left)).trans ?_
  simp only [Term.value, Term.eval_map]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

theorem definitions_iff (N : Interpretation (F.sum G)) :
    N ∈ (definitions ds).admitted ↔ N = Directives.Inline.extend ds (N.reduct Hom.left) := by
  obtain ⟨I, M⟩ := N
  let _ := I
  constructor
  · intro h
    apply congrArg (Interpretation.mk I)
    funext s c
    cases c with
    | inl _ => rfl
    | inr c => exact (definition_iff ds ⟨I, M⟩ s c).mp (h.2 _ ⟨s, c, rfl⟩)
  · intro eq
    rw [eq]
    refine ⟨Set.mem_univ _, ?_⟩
    rintro _ ⟨s, c, rfl⟩
    exact (definition_iff ds _ s c).mpr rfl

end Silmaril.Logic.Lem.Development.Proofs
