module

public import Silmaril.Proofs.SSA.VariantLoop.Term

/-! Isolating failure of coverage on a back edge. The one-round
obstruction is from UniformTotal, for Neel Krishnaswami's O1. -/

public section
noncomputable section
namespace SSA.Pool.VariantLoop.Example.Split.Proofs
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom TotalBounds
open TotalBounds.Example (T K Γ holding before after)
open scoped Pointwise ProdAlg

variable (γ : (model ℕ).env Γ)

theorem entry_two : entry.ex.at γ beginPhase = entry.at (γ, .num 2) beginPhase := by
  rw [LTyR.at_ex]
  ext q
  exact ⟨fun ⟨_, h⟩ => ⟨rfl, h.2⟩, fun h => ⟨.num 2, h⟩⟩

theorem body_total : Lab bodyPost body.wkG entry := by
  rintro ⟨γ, v⟩ (u | u) <;> cases u
  · refine ⟨step beginPhase, fun q mem D _ _ => ?_⟩
    change rank v = 2 ∧ (q = holding γ.2 high ∨ q = holding γ.2 before) at mem
    have dst : q ∈ (entry.lower less less_smul).at (γ, v) endPhase := by
      rw [LTyR.at_lower]
      rcases mem with ⟨eq, rfl | rfl⟩
      · exact ⟨.num 0, show 0 < rank v by omega, rfl⟩
      · exact ⟨.num 1, show 1 < rank v by omega, rfl⟩
    exact bound_return (LeR.refl (ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl)
      (fun _ _ => trivial))) dst
  · by_cases hn : rank v = 0
    · refine ⟨step endPhase, fun q mem D _ _ => ?_⟩
      change q = holding γ.2 (token (rank v)) at mem
      rw [hn] at mem
      exact bound_return (LeR.refl (ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl)
        (fun _ _ => trivial))) (Or.inl mem)
    · refine ⟨releaseN γ.2 (acquireN γ.2 (step endPhase)), fun q mem D _ hp => ?_⟩
      change q = holding γ.2 (token (rank v)) at mem
      rw [token, ite_eq_right hn] at mem
      subst q
      exact TotalBounds.Example.relock (by intro π _; rw [Tree.smul_ret]; rfl) hp (Or.inr rfl)

theorem no_bound :
    ¬ Uniform (out.at γ) (supp γ ∪ supp beginPhase) (loop.den γ beginPhase) (entry.at (γ, .num 2) beginPhase) := by
  rintro ⟨b, hb⟩
  let D : Finset ℕ := supp γ ∪ supp beginPhase ∪ supp (holding γ.2 before).1
  have hi := hb (holding γ.2 high) ⟨rfl, .inl rfl⟩ D Finset.subset_union_left Finset.subset_union_right
  have lo := hb (holding γ.2 before) ⟨rfl, .inr rfl⟩ D Finset.subset_union_left Finset.subset_union_right
  rw [VariantLoop.Example.Proofs.loop_den, ← TotalBounds.Example.loop_den γ ()] at hi
  exact TotalBounds.Example.no_common (o := high) (Obs.allows_self 2 ∅) (by simp [high, before]) γ () b D
    ⟨hi.1, hi.2 _ _ (Obs.allows_self ..), lo.2 _ _ (Obs.allows_self ..)⟩

/-- Even the whole ghost type contains no index covering both possible
feedback holdings at the rank-two bound. -/
theorem no_feedback :
    ¬ ∃ t, ∀ m, less m (.num 2) → ∀ q ∈ entry.at (γ, m) endPhase, q ∈ entry.at (γ, t) endPhase := by
  rintro ⟨t, h⟩
  have hi := h (.num 0) (show 0 < 2 by decide) (holding γ.2 high) rfl
  have lo := h (.num 1) (show 1 < 2 by decide) (holding γ.2 before) rfl
  change holding γ.2 high = holding γ.2 (token (rank t)) at hi
  change holding γ.2 before = holding γ.2 (token (rank t)) at lo
  have e := congrArg Prod.snd (hi.trans lo.symm)
  simp [holding, high, before] at e

end SSA.Pool.VariantLoop.Example.Split.Proofs

namespace SSA.Pool.VariantLoop.Example.Proofs
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom TotalBounds
open TotalBounds.Example (T Γ K Bit holding before decrease)
open scoped Pointwise ProdAlg

/-- The one-round example has no difficulty with the known-index and
feedback tests, even when there is no common initial index. -/
theorem one_round_feedback (o : Obs) (γ : (model ℕ).env Γ) :
    Feedback (TotalBounds.Example.entry o) decrease γ Set.univ := by
  constructor
  · rintro (x | x) _
    · rw [supp_inl, supp_unit]
      exact Finset.empty_subset _
    · rw [supp_inr, supp_unit]
      exact Finset.empty_subset _
  · intro n _ y
    exact ⟨.inl (), Set.mem_univ _, fun m lt q h => lt.1 ▸ ⟨lt, h⟩⟩

theorem one_round_no_entry {o : Obs} (h : o ≠ before) (γ : (model ℕ).env Γ) (x : (model ℕ).lab K) :
    ¬ ∃ n, (TotalBounds.Example.entry o).ex.at γ x ⊆ (TotalBounds.Example.entry o).at (γ, n) x := by
  rintro ⟨n, incl⟩
  obtain ⟨hi, lo⟩ := TotalBounds.Example.admits o γ x
  have hi' : holding γ.2 o = holding γ.2 (TotalBounds.Example.token o n) := incl hi
  have lo' : holding γ.2 before = holding γ.2 (TotalBounds.Example.token o n) := incl lo
  exact h (congrArg Prod.snd (hi'.trans lo'.symm))

end SSA.Pool.VariantLoop.Example.Proofs
