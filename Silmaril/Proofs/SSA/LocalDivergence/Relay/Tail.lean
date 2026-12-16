module

public import Silmaril.SSA.LocalDivergence.Relay.Tail.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Hidden.Defs
public import Silmaril.SSA.LocalDivergence.Relay.StepPaint.Thms
public import Silmaril.SSA.LocalDivergence.Relay.BasePaint.Thms

/-! Projected parents in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs

open Nom Pool SepAlg
open scoped ProdAlg

variable {D K B N : Finset ℤ} {σ σ' τ : Config (Unit ⊕ Tag)} {t u y : ℤ} {g p : PartR}
  {a : Tag} {l : Tail} {l' : Option Tail} {n : ℕ}

theorem tail_root (hk : params ⊆ K) (ha : a.2 ∈ K) : RootSupported K (tailCode a l) := by
  have hw : wire ∈ K := hk (by simp [params])
  cases l with
  | take =>
    apply RootSupported.node
    intro π hπ
    change (⟨.inr .acquire, π wire⟩ : (thrSigF ℤ Formula sig).Act) = _
    rw [hπ wire hw]
  | give =>
    apply RootSupported.node
    intro π hπ
    change (⟨.inr .release, π wire⟩ : (thrSigF ℤ Formula sig).Act) = _
    rw [hπ wire hw]
  | look | blocked => exact RootSupported.node (fun _ _ => rfl)
  | finish =>
    apply RootSupported.ret
    intro π hπ
    change (Sum.inr (a.1 + 1, π a.2) : Unit ⊕ Tag) = Sum.inr (a.1 + 1, a.2)
    rw [hπ _ ha]

private theorem tail_look (a : Tag) :
    tailCode a .look = readMsg (fun m => tailCode a (if accepts a m then .give else .blocked)) := by
  unfold tailCode
  apply congrArg readMsg
  funext m
  split <;> rfl

namespace TailEdge

theorem of_step (hg : Good engine sem D σ g) (ht : σ.pool.val t = some (tailCode a l, p))
    (hs : Step engine sem σ g t B N σ') : ∃ l', TailEdge t a l σ B N l' σ' := by
  cases l with
  | take =>
    obtain ⟨_, _, _, rfl, rfl, ha, rfl⟩ := hs.acquire_inv ht
    exact ⟨_, .take ht ha⟩
  | look =>
    have h := ht
    rw [tail_look] at h
    have hr := read_safe_iff.mp ((hg.safe _ _ _ h).unfold.base .read () _ rfl _ _ (join_emp p.1)).1
    obtain ⟨⟨m⟩, hm⟩ := Option.ne_none_iff_exists'.mp hr
    obtain ⟨rfl, rfl, rfl⟩ := read_inv hs h hm
    exact ⟨_, .look ht hm⟩
  | give =>
    obtain ⟨_, _, _, rfl, rfl, ha, rfl⟩ := hs.release_inv ht
    exact ⟨_, .give ht ha⟩
  | finish =>
    obtain ⟨rfl, rfl, rfl⟩ := hs.ret_inv ht
    exact ⟨_, .finish ht⟩
  | blocked => exact (blocked_inv hs ht).elim

theorem replay (h : TailEdge t a l σ B N l' σ') (hp : Painted y (.inl n) σ τ)
    (hσ : Supports (↑D : Set ℤ) σ) (hw : y ≠ wire) (hg : g.2.2.1.val y = none)
    (ht : σ.pool.val t = some (tailCode a l, p)) (hy : p.2.2.1.val y = none)
    (hu : τ.pool.val t = some (tailCode a l, paint y (.inl n) p))
    (hs : Step engine sem σ g t B N σ') :
    ∃ N' τ', Step engine sem τ g t B N' τ' ∧ D ∪ N' = D ∪ N ∧
      TailEdge t a l τ B N' l' τ' ∧ Painted y (.inl n) σ' τ' := by
  cases h with
  | @take _ q r p' T' ht' ha =>
    have : q = p := congrArg Prod.snd (Option.some.inj (ht'.symm.trans ht))
    subst q
    have hr : supp r ⊆ D := ha.given_subset (Cfg.supports_tbl hσ)
    have hk := hp.step_acquire (g := g) (k := tailCode a .look) hu ha
    refine ⟨_, _, hk, ?_, .take hu (hp.tbl.symm ▸ paint_acquire y (.inl n) ha),
      (hp.withTbl T').setThr ..⟩
    rw [Finset.union_eq_left.mpr ((supp_paint y n r).trans hr), Finset.union_eq_left.mpr hr]
  | @look _ q m ht' hm =>
    have : q = p := congrArg Prod.snd (Option.some.inj (ht'.symm.trans ht))
    subst q
    have hu' := hu
    rw [tail_look] at ht hu'
    exact ⟨_, _, hp.step_read (paint_eq_of_none hg) hs ht hm hu', rfl, .look hu hm, hp.setThr ..⟩
  | @give _ q r p' T' ht' ha =>
    have : q = p := congrArg Prod.snd (Option.some.inj (ht'.symm.trans ht))
    subst q
    obtain ⟨_, _, _, _, hj, _, _, hj', _⟩ := ha.release_inv
    obtain ⟨_, _, hr⟩ := join_assoc hj' hj
    have hpaint : paint y (.inl n) r = r :=
      paint_eq_of_none ((OJoin.eq_none_iff (FMap.join_iff.mp hr.2.2.1 y)).mp hy).1
    have hk := hp.step_release (g := g) (k := tailCode a .finish) hu ha hw.symm hpaint
    exact ⟨_, _, hk, rfl, .give hu (hp.tbl.symm ▸ paint_release y (.inl n) ha hw.symm hpaint),
      (hp.withTbl T').setThr ..⟩
  | @finish _ q ht' =>
    have : q = p := congrArg Prod.snd (Option.some.inj (ht'.symm.trans ht))
    subst q
    obtain ⟨hk, hp'⟩ := hp.step_ret (g := g) hu
    exact ⟨_, _, hk, rfl, .finish hu, hp'⟩

end TailEdge

end SSA.LocalDivergence.Relay.Proofs
