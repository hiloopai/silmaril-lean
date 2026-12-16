module

public import Silmaril.SSA.RAOrder.Global.Defs
import Silmaril.Proofs.SSA.RAOrder.Global.Joins
import Silmaril.SSA.SpawnLaws.Thms

/-! A peer can turn consumption of a view into a reachable fault.
New Silmaril proof for Neel Krishnaswami's *ssa-v2* §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Global.Proofs
open Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {τ ρ σ : A} {h k : WStore A V} {U T Z : View A}
  {c d c' d' : Tree (raSig A V).R Unit} {D : Finset A}

private theorem passive (r : (raW A V).PReaches D c d h c' d' k) :
    (c = ⊥ ∨ c = Tree.ret ()) → ¬ (raW A V).Faults d h →
    ¬ (raW A V).Faults c' k ∧ ¬ (raW A V).Faults d' k := by
  induction r with
  | refl =>
    rintro (rfl | rfl) ok
    · exact ⟨(raW A V).not_faults_bot, ok⟩
    · exact ⟨(raW A V).not_faults_ret, ok⟩
  | step st _ _ ih =>
    intro idle ok
    cases st with
    | left st =>
      rcases idle with rfl | rfl
      · exact ((raW A V).not_step_bot st).elim
      · exact ((raW A V).not_step_ret st).elim
    | right st =>
      refine ih idle ?_
      rintro ⟨e, u, a, f, path, node, bad⟩
      exact ok ⟨e, u, a, f, .step st path, node, bad⟩

/-- Each of two joins into ρ leaves the other join enabled. -/
private theorem same_survivor (tr : τ ≠ ρ) (ts : τ ≠ σ) (rs : ρ ≠ σ)
    (a : h.val.val τ = some (.view U)) (b : h.val.val ρ = some (.view T))
    (z : h.val.val σ = some (.view Z))
    (r : (raW A V).PReaches D (joinBot ρ τ) (joinThen ρ σ (Tree.ret ())) h c' d' k) :
    ¬ (raW A V).Faults c' k ∧ ¬ (raW A V).Faults d' k := by
  cases r with
  | refl =>
    exact ⟨(joinBot_out tr.symm b a).1, join_safe rs b z (fun _ => (raW A V).not_faults_ret)⟩
  | step st _ path =>
    cases st with
    | left st =>
      obtain ⟨_, eq, _, L, R, _, _, put⟩ := (join_step_iff supported_bot).mp st
      apply passive path (.inl eq)
      apply join_safe (U := L ⊔ R) (T := Z) rs _ _ (fun _ => (raW A V).not_faults_ret)
      · rw [put, Store.put_val_self]
      · rw [put, Store.put_val_ne _ _ rs.symm, Store.put_val_ne _ _ ts.symm, z]
    | right st =>
      obtain ⟨_, eq, _, L, R, _, _, put⟩ := (join_step_iff (Tree.finSupp_ret ())).mp st
      apply And.symm
      apply passive path.swap (.inr eq)
      apply join_safe (U := L ⊔ R) (T := U) tr.symm _ _ (fun _ => (raW A V).not_faults_bot)
      · rw [put, Store.put_val_self]
      · rw [put, Store.put_val_ne _ _ tr, Store.put_val_ne _ _ ts, a]

private theorem known (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d) (h : WStore A V) :
    ∃ D : Finset A, Known D c d h := by
  obtain ⟨s, hs⟩ := sc
  obtain ⟨t, ht⟩ := sd
  exact ⟨s ∪ t ∪ supp h, hs.mono (by intro x hx; simp [hx]),
    ht.mono (by intro x hx; simp [hx]), Finset.subset_union_right⟩

theorem overlapping_peer (tr : τ ≠ ρ) (ts : τ ≠ σ) (rs : ρ ≠ σ)
    (a : h.val.val τ = some (.view U)) (b : h.val.val ρ = some (.view T))
    (z : h.val.val σ = some (.view Z)) :
    let M := raW A V
    let t := joinThen ρ σ (Tree.ret ())
    M.Faults (raWSched.inter (joinBot τ ρ) t) h ∧
      ¬ M.Faults (raWSched.inter (joinBot ρ τ) t) h ∧
      ¬ M.RefAt (raWSched.inter (joinBot τ ρ) t) (raWSched.inter (joinBot ρ τ) t) h := by
  let t : Tree (raSig A V).R Unit := joinThen ρ σ (Tree.ret ())
  have st : Tree.FinSupp A t := Tree.finSupp_node_const _ (Tree.finSupp_ret ())
  have ok : ¬ (raW A V).Faults (raWSched.inter (joinBot ρ τ) t) h := by
    obtain ⟨_, g⟩ := known (supported ρ τ) st h
    apply raWSched.not_faults_inter raW_equivariant raW_noInvent g
    intro _ _ _ path
    obtain ⟨left, right⟩ := same_survivor tr ts rs a b z path
    exact ⟨fun _ _ node bad => left ⟨_, _, _, _, .refl .., node, bad⟩,
      fun _ _ node bad => right ⟨_, _, _, _, .refl .., node, bad⟩⟩
  have fault : (raW A V).Faults (raWSched.inter (joinBot τ ρ) t) h := by
    obtain ⟨D, g⟩ := known (supported τ ρ) st h
    obtain ⟨k, first⟩ := step_exists tr a b supported_bot
    obtain ⟨_, _, _, _, _, _, _, put⟩ := (join_step_iff supported_bot).mp first
    have bad : (raW A V).step ⟨.join, (ρ, σ)⟩ k = none := by
      by_contra enabled
      obtain ⟨_, _, _, present, _⟩ := join_ne_none_iff.mp (sub_step_ne_none.mp enabled)
      rw [put, Store.put_val_ne _ _ tr.symm, Store.put_val_self] at present
      cases present
    apply (Silmaril.SSA.SpawnLaws.faults_inter_iff raWSched raW_equivariant raW_noInvent g).mpr
    exact ⟨⊥, t, k, .step (.left first) (Finset.disjoint_empty_left _) (.refl ..),
      by simp, .inr ⟨_, _, rfl, bad⟩⟩
  exact ⟨fault, ok, fun r => (r.resolve_left ok).1 fault⟩

end SSA.RAOrder.Global.Proofs
