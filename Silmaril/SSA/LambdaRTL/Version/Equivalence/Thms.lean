module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Defs

/-! Natural normalization isomorphisms on classes of acyclic programs. Both horizontal
maps apply versionTop. The vertical maps keep the representative and change its semantics. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence

open CategoryTheory

variable {V L F : Type} [DecidableEq V] [DecidableEq L]
variable {M : Type → Type} [Monad M] {α : Type}

/-- Every extension of the version-zero input gives the same computation. -/
theorem Lexical.eval_zero (r : Lexical V L F) (m : Model F M α)
    (ρ : V × ℕ → α) (σ : V → α) (h : ∀ x, ρ (x, 0) = σ x) :
    r.body.evalSSA m ρ = r.body.evalSSA m (σ ∘ Prod.fst) := by
  obtain ⟨Γ, zero, s⟩ := r.scope
  apply Region.evalSSA_congr; rintro ⟨x, k⟩ hk
  cases zero _ (Region.fv_subset_of_isSSA s hk); exact h x

variable [LawfulMonad M]

/-- Flattening preserves the store execution before the projection (CFG.run_flatten). -/
theorem execute_eq_evalObs (m : Model F M α) (r : Region V L F) (σ : V → α) :
    execute m r σ = r.evalObs m σ := by
  simp only [execute, CFG.run_flatten, Functor.map_map]
  rfl

theorem execute_eq_evalSSA (m : Model F M α) {r : Region V L F} {Γ : Finset V}
    (s : r.IsSSA Γ) (ρ : V → α) : execute m r ρ = r.evalSSA m ρ :=
  (execute_eq_evalObs m r ρ).trans (Region.evalObs_eq_evalSSA_of_isSSA m s ρ)

theorem execute_versionTop (m : Model F M α) (pairs : m.PairLawful)
    (r : Region V L F) (ρ : V × ℕ → α) :
    execute m (versionTop r) ρ = execute m r (fun x => ρ (x, 0)) := by
  rw [execute_eq_evalSSA m (versionTop_isSSA r), execute_eq_evalObs]
  exact versionTop_evalSSA m pairs r _ ρ (fun _ => rfl)

/-- Lowering works for every admitted SSA tree, including trees outside the compiler image. -/
theorem lower_evalObs [Infinite V] (m : Model F M α) (r : Lexical V L F) (σ : V → α) :
    (lower r).evalObs m σ = r.body.evalSSA m (σ ∘ Prod.fst) := by
  rw [lower, Region.evalObs_rename_on m (deversion_injOn _) _ (fun _ h => h)
    (σ := σ ∘ RoundTrip.deversion r.body.vars) (fun _ _ => rfl),
    Region.evalObs_eq_evalSSA_of_isSSA m r.scope.choose_spec.2]
  exact r.eval_zero _ _ _ (fun x => by simp)

variable (V L M α)

def rtlExecution : (rtl V L M α).Execution :=
  ⟨fun m => execute m.val, fun m => execute_eq_evalObs m.val⟩

def ssaExecution : (ssa V L M α).Execution :=
  ⟨fun m r σ => execute m.val r.body (σ ∘ Prod.fst),
    fun m r σ => execute_eq_evalSSA m.val r.scope.choose_spec.2 (σ ∘ Prod.fst)⟩

def forward : (rtl V L M α).Translation (ssa V L M α) :=
  ⟨normalize, fun m r σ => versionTop_evalSSA m.val m.property r σ _ (fun _ => rfl)⟩

variable [Infinite V]

noncomputable def backward : (ssa V L M α).Translation (rtl V L M α) :=
  ⟨lower, fun m => lower_evalObs m.val⟩

variable (R : M (L × α) → M (L × α) → Prop)

/-- Denotational normalization for any comparison of whole computations. -/
noncomputable def denIso : ((rtl V L M α).institution R).I ≅ ((ssa V L M α).institution R).I :=
  (forward V L M α).iso (backward V L M α) R

/-- The same normalization between independently executed programs. -/
noncomputable def opIso :
    ((rtlExecution V L M α).presentation.institution R).I ≅
      ((ssaExecution V L M α).presentation.institution R).I :=
  ((forward V L M α).execute _ _).iso ((backward V L M α).execute _ _) R

/-- Normalization commutes with adequacy as natural isomorphisms of room functors. -/
theorem square :
    (opIso V L M α R).trans ((ssaExecution V L M α).iso R) =
      ((rtlExecution V L M α).iso R).trans (denIso V L M α R) :=
  Presentation.square _ _ _ _ _

end Silmaril.SSA.LambdaRTL.Version.Equivalence
