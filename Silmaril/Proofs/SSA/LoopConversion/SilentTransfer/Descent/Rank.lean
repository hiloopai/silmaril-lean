module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Descent.Lift

/-! From one-step cost and stock tests to descent on actual name losses.
The feedback judgments are for Neel Krishnaswami's standard SC heap. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

noncomputable section

open UniformSwap.Contact.Descendants

universe r

variable (vt : CValidLab (.prod K J) t J)
  {γ : (model A).env Γ} {o : Obs} {x y : Entry A m} {R : Set (Entry A m)}

include vt

/-- Check a property of all true feedbacks by strengthening the post
of just the original round. -/
theorem post (b : Feedback t γ x y)
    (v : ∀ D, supp γ ∪ supp x ⊆ D → (model A).Mt.SafeDRev (thr A).sem
      (fun _ => sumPost Set.univ R) (fun _ => ∅) D (t.den γ x.1) x.2) : y ∈ R := by
  apply (round (γ := γ) (o := Obs.none) subset_rfl vt).checkBack b
  intro D sub hx hp
  have bound : supp x ⊆ D := by
    rw [supp_prod]
    exact Finset.union_subset (SSA.Ref.supp_of_supports_ret hx) hp
  exact (v D (Finset.union_subset sub bound)).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

theorem feedback_mem (b : Feedback t γ x y) (hx : x ∈ postD J γ o) : y ∈ postD J γ o := by
  apply (round (γ := γ) (o := o) subset_rfl vt).checkBack b
  intro D sub h hp
  have v := (round (γ := γ) (o := o) subset_rfl vt).validBack sub h ⟨hx, hp⟩
  exact v.conseq (by rintro _ ⟨_ | _, _⟩ m; exact trivial; exact m.1.1) (fun _ => subset_rfl)

variable {α : Type r} [Preorder α] {cost : Entry A m → α} {stock : Entry A m → Finset A}
  (rank : LossRank J t h γ o cost stock)

include rank

private theorem prefix_cost (p : After (model A).Mt (thr A).sem (supp γ) (t.den γ) x y) (mem : x ∈ postD J γ o) :
    y ∈ postD J γ o ∧ cost y ≤ cost x := by
  induction p with
  | refl => exact ⟨mem, le_rfl⟩
  | tail _ e ih =>
    rcases e with b | ⟨π, fix, rfl⟩
    · exact ⟨feedback_mem vt b ih.1, ((rank.step _ ih.1 _ b).elim le_of_lt And.left).trans ih.2⟩
    exact ⟨respects subset_rfl π fix _ _ ih.1, (rank.rename _ ih.1 π fix).trans ih.2⟩

private theorem batch (p : Relation.ReflTransGen (Feedback t γ) x y) (mem : x ∈ postD J γ o) :
    y ∈ postD J γ o ∧ (cost y < cost x ∨ cost y ≤ cost x ∧ stock y ⊆ stock x) := by
  induction p with
  | refl => exact ⟨mem, .inr ⟨le_rfl, subset_rfl⟩⟩
  | tail _ b ih =>
    refine ⟨feedback_mem vt b ih.1, ?_⟩
    have k := rank.step _ ih.1 _ b
    rcases ih.2 with d | ⟨le, small⟩
    · exact .inl (lt_of_le_of_lt (k.elim le_of_lt And.left) d)
    rcases k with d | ⟨l, s⟩
    · exact .inl (lt_of_lt_of_le d le)
    exact .inr ⟨l.trans le, s.trans small⟩

theorem drops (loss : NewLoss J t h γ o y x) : cost y < cost x := by
  obtain ⟨mx, b, mb, first, path, my, i, absent, erased⟩ := loss
  have start := (prefix_cost vt rank first mx).2
  rcases (batch vt rank path mb).2 with d | ⟨_, small⟩
  · exact lt_of_lt_of_le d start
  have ms := rank.bound b mb (small (rank.covers _ my i erased))
  obtain ⟨_, _, _, e⟩ := erased
  exact ((Finset.mem_sdiff.mp e).2 (Finset.mem_union_left _
    (Finset.mem_union_left _ ((Finset.mem_union.mp ms).resolve_right absent)))).elim

theorem founded_loss [WellFoundedLT α] : WellFounded (NewLoss J t h γ o) :=
  (InvImage.wf cost wellFounded_lt).mono (fun _ _ e => drops vt rank e)

omit rank
variable (ve : CValidLab L e K) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)

include ve vu vh ph ends

theorem chain_of_failure (one : Single J h) (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (bad : ¬ CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J) :
    ¬ (poolEqRuns A).Unif ∧ ∃ γ o, ∃ x : ℕ → Entry A m, ∀ n, NewLoss J t h γ o (x (n + 1)) (x n) := by
  have fail := mt (descent ve vt vu vh ph ends one sq) bad
  refine ⟨fun unif => fail (.inl unif), ?_⟩
  by_contra no
  apply fail
  right
  intro γ o
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  exact ⟨fun ⟨x, h⟩ => no ⟨γ, o, x, h⟩⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs
