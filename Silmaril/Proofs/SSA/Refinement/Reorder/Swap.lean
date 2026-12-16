module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolUnframe.Thms

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolSwap.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {a t : 𝔸} {Q : Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}
  {pp pp' px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}
variable {c : Tree (thrSigF 𝔸 Fml S).R X} {psh : Part 𝔸 W Fml} {υ υ' : Cfg 𝔸 S W Fml X}

theorem step_down_all (h : FJThr a t Q c c ca ps psh emp ps σ υ)
    (hF : FitsAt sem υ g z') (hs : Step M sem υ g t B N υ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem (fun _ _ _ _ _ => True) Qr Sp D₀ c ps) (hd : Disjoint B D₀)
    (hnr : ∀ v, c ≠ Tree.ret v) (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (c' : Tree (thrSigF 𝔸 Fml S).R X) (ps' psh' z : Part 𝔸 W Fml),
      FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g t B N σ' ∧
      FJThr a t Q c' c' ca ps' psh' emp ps' σ' υ' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.fits_down hF
  obtain ⟨υ₀, hυ₀⟩ : ∃ υ₀, υ₀ = υ.setThr t c ps := ⟨_, rfl⟩
  have ht₀ : υ₀.pool.val t = some (c, ps) := by
    rw [hυ₀]
    exact FMap.val_insert_self _ _ _
  have hυ : υ₀.setThr t c psh = υ := by
    rw [hυ₀, Cfg.setThr_setThr, Cfg.setThr_self h.thr_t]
  have htb : υ₀.toTbl = υ.toTbl := by rw [hυ₀]; rfl
  have hout : υ₀.out = υ.out := by rw [hυ₀]; rfl
  have ha₀ : υ₀.pool.val a = some (ca, emp) := by
    rw [hυ₀]
    exact (FMap.val_insert_of_ne _ h.ne _).trans h.thr_a
  obtain ⟨gf, hgf, hF₀⟩ := FitsAt.unframe (σ := υ₀) (c' := c) (by rw [hυ]; exact hF) ht₀ h.hd
  obtain ⟨υ₁, c', p', pf', hstep₀, ht₁, hpf', e₁, _⟩ :=
    Step.unframe_of (σ := υ₀) (by rw [hυ]; exact hs) ht₀ h.hd hgf hF₀ hsafe hd hnr hns
  have hA : FJL a t Q (fun u v w => v = u ∧ w = some (ca, emp)) σ υ₀ := by
    refine ⟨?_, ht₀.trans h.thr_s.symm, ha₀⟩
    rw [hυ₀]
    exact h.fj.setThr_right_t _ _
  obtain ⟨σ', hstep, hA₁⟩ := Step.carry_ren
    (R := fun υ σ => FJL a t Q (fun u v w => v = u ∧ w = some (ca, emp)) σ υ)
    (g' := g) (s' := t) fjl_carries_down
    (fun c p hR => ⟨hR.1.setThr h.ne.symm c p,
      (FMap.val_insert_self _ _ _).trans (FMap.val_insert_self _ _ _).symm,
      (FMap.val_insert_of_ne _ h.ne _).trans hR.2.2⟩)
    hstep₀ hA
    (by
      show σ.toTbl = υ₀.toTbl.thDel a
      rw [htb, h.fj.tbl, Tbl.thDel_thIns_self, Tbl.thDel_of_none h.fj.na])
    haB
    (fun c₁ p₁ hc => by
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht₀.symm.trans hc))
      exact not_mem_of_join_hdl h.hd)
    (h.thr_s.trans ht₀.symm)
    (fun v p e => hnr v (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun κ p e => hns κ (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hF₀.prod
      exact ⟨z, hFσ.prod, ez, fun b _ hb hb' => hb (by
        rw [er, FMap.dom_insert]
        exact Finset.mem_insert_of_mem hb')⟩)
    (fun b _ hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some ht₀)
      have hba : b ≠ a := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some ha₀)
      refine ⟨fun hm => hbp ?_, ?_, hbt, hba⟩
      · rw [hυ₀]
        show b ∈ (υ.pool.insert t _).dom
        rw [FMap.dom_insert]
        exact Finset.mem_insert_of_mem ((h.fj.mem_pool (FMap.mem_dom_of_eq_some h.thr_s)
          (FMap.mem_dom_of_eq_some h.thr_t) hba).2 hm)
      · rw [← h.fj.out, ← hout]
        exact hbo)
  refine ⟨σ', c', p', pf', z, hFσ, ez, hstep, ⟨?_, hA₁.2.1.symm.trans ht₁, ?_, ?_,
    join_comm (join_emp p'), hpf', h.ne⟩⟩
  · rw [e₁]
    exact hA₁.1.setThr_right_t _ _
  · rw [e₁]
    exact FMap.val_insert_self _ _ _
  · rw [e₁]
    exact (FMap.val_insert_of_ne _ h.ne _).trans hA₁.2.2

variable {Z : Type u} {x : Tree (thrSigF 𝔸 Fml S).R Z} {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}

theorem step_par_down
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g t B N τ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem (fun _ _ _ _ _ => True) Qr Sp D₀ (Tree.bind x k) ps) (hd : Disjoint B D₀) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' := by
  have hta : t ≠ a := h.ne.symm
  have hnrb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) v, Tree.bind x k₀ ≠ Tree.ret v :=
    fun k₀ => Tree.bind_ne_ret_of_ne hnr
  have hnsb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) κ,
      Tree.bind x k₀ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ := fun k₀ κ e => by
    obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node hnr e
    exact hns κ₁ e₁
  -- the step, with the other continuation
  obtain ⟨α, κ, b, p₁, hxe, ht₁, hstep₁⟩ := hs.cont (k' := k) h.thr_t hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  obtain ⟨psh, gx, hpsh, hgx, hpxa, hFE, hFm, hM⟩ := h.merged hF (Tree.bind x k)
  -- the part of the child goes to the environment, and then to the parent
  have ha₁ : (τ.setThr t (Tree.bind x k) pp').pool.val a = some (ca, px) :=
    (FMap.val_insert_of_ne _ h.ne _).trans h.thr_a
  obtain ⟨τ₀', hstep₂, rfl, ha₂⟩ := hstep₁.emp_thr hta ha₁ hgx
  rw [Cfg.setThr_comm τ hta] at hstep₂
  obtain ⟨c', p', pf', ht₃, hpf', hstep₃⟩ := hstep₂.frame_of_fits ⟨z', hFE⟩
    (FMap.val_insert_self _ _ _) hpsh hgx (hnrb k) (hnsb k)
  rw [Cfg.setThr_setThr] at hstep₃
  have ht₃' : ((τ'.setThr t (Tree.bind (κ b) k) p₁).setThr a ca emp).pool.val t =
      some (Tree.bind (κ b) k, p₁) :=
    (FMap.val_insert_of_ne _ hta _).trans (FMap.val_insert_self _ _ _)
  obtain ⟨hc', hp'⟩ := Prod.mk.inj (Option.some.inj (ht₃.symm.trans ht₃'))
  subst hc'
  subst hp'
  -- the handle is taken from the part
  obtain ⟨σ', c'', ps', psh', z, hFσ, ez, hstepσ, hM'⟩ :=
    step_down_all hM hFm hstep₃ haB hsafe hd (hnrb k) (hnsb k)
  obtain ⟨hc'', hpsh'⟩ := Prod.mk.inj (Option.some.inj
    (hM'.thr_t.symm.trans (FMap.val_insert_self _ _ _)))
  subst hc''
  subst hpsh'
  obtain ⟨pp₁, h1, h2⟩ := join_hdl_left hpf' hM'.hd hpxa
  refine ⟨σ', α, κ, b, pp₁, _, _, z, hxe, hFσ, ez, hstepσ,
    ⟨hM'.fj.of_setThr_right_t.of_setThr_right_a.of_setThr_right_t, hM'.thr_s, ht₁, ?_,
      join_comm h2, h1, h.ne⟩⟩
  exact (FMap.val_insert_of_ne _ h.ne _).symm.trans ha₂

theorem step_par_up
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem (fun _ _ _ _ _ => True) Qr Sp D₀ (Tree.bind x k') pp') (hd : Disjoint B D₀) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g t B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' := by
  have hta : t ≠ a := h.ne.symm
  have hnrb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) v, Tree.bind x k₀ ≠ Tree.ret v :=
    fun k₀ => Tree.bind_ne_ret_of_ne hnr
  have hnsb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) κ,
      Tree.bind x k₀ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ := fun k₀ κ e => by
    obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node hnr e
    exact hns κ₁ e₁
  obtain ⟨psh, gx, hpsh, hgx, hpxa, -, hFm, hM⟩ := h.merged hF (Tree.bind x k)
  -- the step, with the handle in the part
  obtain ⟨υ', c', ps', psh', hstep₁, hM'⟩ := hM.step_up_all hFm hs haB (hnrb k) (hnsb k)
  -- the other continuation
  obtain ⟨α, κ, b, p₁, hxe, ht₁, hstep₂⟩ := hstep₁.cont (k' := k') (FMap.val_insert_self _ _ _)
    hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  rw [Cfg.setThr_setThr] at hstep₂
  obtain ⟨hc', hpsh'⟩ := Prod.mk.inj (Option.some.inj (hM'.thr_t.symm.trans ht₁))
  subst hc'
  subst hpsh'
  -- the part of the child is taken from the part, and goes to the child
  obtain ⟨psh₂, gx₂, hpsh₂, hgx₂, -, hFE', -, -⟩ := h.merged hF (Tree.bind x k')
  obtain rfl := join_func hpsh hpsh₂
  obtain rfl := join_func hgx hgx₂
  obtain ⟨τ₀', c₂, p₂, pf₂, hstep₃, ht₃, hpf₂, e₃, _⟩ :=
    Step.unframe_of (σ := (τ.setThr a ca emp).setThr t (Tree.bind x k') pp')
      (by rw [Cfg.setThr_setThr]; exact hstep₂) (FMap.val_insert_self _ _ _) hpsh hgx hFE' hsafe hd
      (hnrb k') (hnsb k')
  have e₄ := congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.pool.val t) e₃
  obtain ⟨hc₂, hp₂⟩ := Prod.mk.inj (Option.some.inj
    ((FMap.val_insert_self _ _ _).symm.trans (e₄.trans (FMap.val_insert_self _ _ _))))
  subst hc₂
  subst hp₂
  rw [← Cfg.setThr_comm τ hta, Cfg.setThr_self h.thr_t] at hstep₃
  obtain ⟨τ', hstep₄, rfl, ha₄⟩ := hstep₃.unemp_thr hta h.thr_a hgx
  obtain ⟨pp₁, h1, h2⟩ := join_hdl_left hpf₂ hM'.hd hpxa
  have hfj : FJ a t Q σ' τ' := by
    have h3 := hM'.fj.setThr_right_t (Tree.bind (κ b) k') psh'
    rw [e₃] at h3
    exact h3.of_setThr_right_t.of_setThr_right_a
  exact ⟨τ', α, κ, b, pp₁, _, _, hxe, hstep₄, ⟨hfj, hM'.thr_s,
    (FMap.val_insert_of_ne _ hta _).symm.trans ht₃, ha₄, join_comm h2, h1, h.ne⟩⟩

end SSA.Refinement.Reorder.Proofs
