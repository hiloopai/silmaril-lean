module

public import Silmaril.Logic.Lem.Pattern.Source.Lowering

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Proofs
open Core Linker Reconstruction.Expression
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Pattern.Expression.Rows} (A : Arms R l a rows)
  {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {x : Val δ a}

theorem env_to {ls : List String} {Γ : Ctx ps.length ls.length}
    (s : SameScope l ls Γ) (ρ : Env δ l.ctx) : s.env δ (toScope s δ ρ) = ρ := by
  simp only [toScope, SameScope.env, cast_cast, cast_eq]

theorem child_eval (e : Surface.Expr) (b : (atScope l e a).Code F) (δ : TyEnv ps.length) (ρ : Env δ l.ctx) :
    ((scope l).property.inward b).eval M δ ρ = b.eval M δ (toScope (scope l).property δ ρ) := by
  simpa only [env_to] using (scope l).property.eval_inward M δ b (toScope (scope l).property δ ρ)

theorem priority (h : A.Hits δ ρ x) : ∃ i σ, A.Priority δ ρ x i σ := by
  obtain ⟨i, σ, hit⟩ := h
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases prev : ∃ j < i, ∃ τ, (A.pat j).Matches δ x l ρ τ
    · obtain ⟨j,hj,τ,h⟩ := prev
      exact ih j hj τ h
    · exact ⟨i,σ,hit,fun j hj p => prev ⟨j,hj,p⟩⟩

theorem unique {i j : Fin rows.length} {σ τ}
    (h : A.Priority δ ρ x i σ) (k : A.Priority δ ρ x j τ) : i = j ∧ HEq σ τ := by
  have eq := le_antisymm (le_of_not_gt fun lt => h.2 j lt ⟨τ,k.1⟩) (le_of_not_gt fun lt => k.2 i lt ⟨σ,h.1⟩)
  subst j
  exact ⟨rfl, heq_of_eq ((A.pat i).matches_unique δ x ρ h.1 k.1)⟩

theorem select_eq {i σ} (h : A.Priority δ ρ x i σ)
    (rhs : ∀ j, (A.sites r j).Value δ) (miss : Val δ r) :
    A.select δ rhs ρ x miss = rhs i (toScope (scope _).property δ σ) := by
  have existsHit : ∃ j τ, A.Priority δ ρ x j τ := ⟨i,σ,h⟩
  rw [Arms.select, dite_eq_left existsHit]
  obtain ⟨rfl,he⟩ := unique A h existsHit.choose_spec.choose_spec
  rw [eq_of_heq he]

variable (bs : ∀ i, (A.sites r i).Code F)

theorem aligned : Aligned R rows (A.clauses bs) := by
  refine ⟨List.length_ofFn.symm, ?_⟩
  intro j c hc
  simp only [Arms.clauses, List.getElem?_ofFn] at hc
  split at hc
  · rename_i hj
    cases hc
    exact ⟨_, _, List.getElem?_eq_getElem hj, A.resolved ⟨j,hj⟩⟩
  · contradiction

theorem hits : A.Hits δ ρ x ↔ ∃ c ∈ A.clauses bs, ∃ σ, c.pat.Matches δ x l ρ σ := by
  simp only [Arms.Hits, Arms.clauses, List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩, fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩⟩

theorem first {k : Nat} {y : Val δ r} (h : First δ ρ x (A.clauses bs) k y) :
    ∃ i σ, i.val = k ∧ A.Priority δ ρ x i σ ∧ (bs i).eval M δ (toScope (scope _).property δ σ) = y := by
  obtain ⟨⟨c,σ,eq,hit,value⟩,prior⟩ := h.spec δ
  simp only [Arms.clauses, List.getElem?_ofFn] at eq
  split at eq
  · rename_i hk
    cases eq
    refine ⟨⟨k,hk⟩,σ,rfl,⟨hit,fun j hj => ?_⟩,?_⟩
    · exact prior j.val hj (A.clause bs j) (by simp [Arms.clauses, j.isLt])
    · exact (child_eval (rows[k]).2 (bs ⟨k,hk⟩) δ σ).symm.trans value
  · contradiction

theorem returns {miss y : Val δ r} (h : Partial.Returns δ ρ x (A.clauses bs) miss y) :
    y = A.select δ (fun i => (bs i).eval M δ) ρ x miss := by
  rcases h with ⟨k,hit⟩ | ⟨no,rfl⟩
  · obtain ⟨i,σ,_,win,eq⟩ := first A bs hit
    exact eq.symm.trans (select_eq A win (fun i => (bs i).eval M δ) miss).symm
  · have absent : ¬ ∃ i σ, A.Priority δ ρ x i σ := fun ⟨i,σ,h⟩ => no ((hits A bs).mp ⟨i,σ,h.1⟩)
    rw [Arms.select, dite_eq_right absent]

theorem bodies_eq : bodies rows (A.clauses bs) = premises (A.sites r) bs := by
  apply List.ext_getElem
  · simp [premises, bodies, Arms.clauses]
  · intro i h k
    simp only [premises, bodies, Arms.clauses, List.getElem_zipWith, List.getElem_ofFn]
    rw [List.getElem_ofFn]
    simp only [Arms.clause, child, premise, Arms.sites, atScope]
    erw [SameScope.out_in]
    rfl

end Silmaril.Logic.Lem.Pattern.Source.Proofs
