module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolUnframe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolForkJoin.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace Ve04d168e.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Mid

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {pp pp' : Part 𝔸 W Fml} {Z : Type u}
  {x : Tree (thrSigF 𝔸 Fml S).R Z} {px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}
  {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}

theorem FJThr.step_body_of {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qa : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Spa : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Da : Finset 𝔸} (hsa : M.SafeDFRev sem Rel Qa Spa Da (Tree.bind x k') px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' ∧
        Rel Qa Spa (Da ∪ N) (Tree.bind (κ b) k') px' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.fits_down hF
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = σ.setThr t (Tree.bind x k') px := ⟨_, rfl⟩
  have ht₀ : S₀.pool.val t = some (Tree.bind x k', px) := by
    rw [hS₀]
    exact FMap.val_insert_self _ _ _
  have hσ₀ : ∀ c p, S₀.setThr t c p = σ.setThr t c p := fun c p => by
    rw [hS₀, Cfg.setThr_setThr]
  have hσ₁ : S₀.setThr t (Tree.bind x k) ps = σ := by
    rw [hσ₀, Cfg.setThr_self h.thr_s]
  obtain ⟨gf, hgf, hF₀⟩ := FitsAt.unframe (σ := S₀) (c' := Tree.bind x k)
    (by rw [hσ₁]; exact hFσ) ht₀ h.split
  have hA : FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u) S₀ τ := by
    rw [hS₀]
    exact ⟨h.fj.setThr_left h.ne _ _, h.thr_t, h.thr_a.trans (FMap.val_insert_self _ _ _).symm⟩
  have hnrb : ∀ v, (Tree.bind x k') ≠ Tree.ret v := Tree.bind_ne_ret_of_ne hnr
  have hnsb : ∀ κ, (Tree.bind x k') ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
    fun κ e => by
      obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node hnr e
      exact hns κ₁ e₁

  obtain ⟨α, κ, b, p₁, hxe, ht₁, hstep₁⟩ := hs.cont (k' := k') h.thr_s hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  rw [← hσ₀] at hstep₁

  obtain ⟨S₁, c', p', pf', hstep₀, ht₂, hpf', e₁, hsa'⟩ := hstep₁.unframe_of ht₀ h.split hgf hF₀
    hsa hd hnrb hnsb
  have e₂ := congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.pool.val t) e₁
  obtain ⟨hc', hp'⟩ := Prod.mk.inj (Option.some.inj
    ((FMap.val_insert_self _ _ _).symm.trans (e₂.trans (FMap.val_insert_self _ _ _))))

  obtain ⟨τ₁, hstep, hA₁⟩ := Step.carry_ren
    (R := FJL a t Q (fun u v w => v = some (ct, pp') ∧ w = u))
    (g' := g) (s' := a) fjl_carries_up
    (fun c p hR => ⟨(hR.1.setThr_left h.ne c p).setThr_right c p,
      (FMap.val_insert_of_ne _ h.ne.symm _).trans hR.2.1,
      (FMap.val_insert_self _ _ _).trans (FMap.val_insert_self _ _ _).symm⟩)
    hstep₀ hA
    (by
      show τ.toTbl = S₀.toTbl.thIns a (Q, .running)
      rw [h.fj.tbl, hS₀]
      rfl)
    haB (fun c p hc => h.no_hdl hF (h.thr_a.trans (ht₀.symm.trans hc)) h.ne)
    (h.thr_a.trans ht₀.symm)
    (fun v p e => hnrb v (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun κ p e => hnsb κ (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hF₀.prod
      refine ⟨z', hF.prod, ez.symm, fun b hbB hb hb' => ?_⟩
      rw [er, FMap.dom_insert] at hb'
      rcases Finset.mem_insert.1 hb' with e | hb'
      · exact haB (e ▸ hbB)
      · exact hb hb')
    (fun b hb hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some ht₀)
      have hba : b ≠ a := fun e => haB (by rw [hb, e]; exact Finset.mem_singleton_self a)
      refine ⟨fun hm => hbp ?_, ?_, hbt, hba⟩
      · rw [hS₀]
        show b ∈ insert t σ.pool.dom
        exact Finset.mem_insert_of_mem ((h.fj.mem_pool (FMap.mem_dom_of_eq_some h.thr_s)
          (FMap.mem_dom_of_eq_some h.thr_t) hba).1 hm)
      · rw [h.fj.out]
        rw [hS₀] at hbo
        exact hbo)
  have hσ' : σ' = S₁.setThr t (Tree.bind (κ b) k) p₁ := by
    rw [← Cfg.setThr_self ht₁, ← Cfg.setThr_setThr σ' t (Tree.bind (κ b) k') _ p₁,
      e₁, Cfg.setThr_setThr]
  refine ⟨τ₁, α, κ, b, p', p₁, hxe, hstep, ⟨?_, ?_, hA₁.2.1, ?_, ?_, h.hd, h.ne⟩, ?_⟩
  · rw [hσ']
    exact hA₁.1.setThr_left h.ne _ _
  · exact ht₁
  · rw [hA₁.2.2, ht₂, hc']
  · rw [hp']
    exact hpf'
  · rw [hc']
    exact hsa'

end Mid

end Ve04d168e.SC.Pool.Proofs

end SSA
