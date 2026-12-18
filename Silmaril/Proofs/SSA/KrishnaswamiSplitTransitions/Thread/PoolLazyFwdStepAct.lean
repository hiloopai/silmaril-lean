module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdStepAct.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepNew.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepAct.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdStep_act (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr TreeIsAct := by
  intro H θ pre gh x D σr σr' q t B N z c p l hat hF hs hd ht hK hck hsafe hout
  obtain ⟨k₀, v₀, κ₀, rfl⟩ := hK
  have hs0 := hs
  cases hs0 with
  | fork ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | stop ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | stopRest ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | ret ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => Tree.ret_ne_node _ _ _ h.symm)
  | join ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | detach ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | newlock ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | acquire ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | release ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | destroy ht' =>
    exact absurd ((Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))).1)
      (fun h => by have := congrArg ActSig.Act.kind (Tree.node_act_inj h); cases this)
  | @base k v κ p₁ e z₀ B b w' h' ht' hbj hj hact hj' =>
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
  have hv := Tree.node_act_inj h1
  cases hv
  obtain rfl := Tree.node_inj h1
  clear h1
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hW := H.back.w1
  have hWp := part_W1 (Fml := Fml) hW
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  obtain ⟨-, hc, -⟩ := Cfg.supports_thr hsσ ht
  have hvs : supp v₀ ⊆ s :=
    supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k₀) hc)
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  -- a renaming that moves the names made off the lazy side
  obtain ⟨ρ, hρF, hρB⟩ := exists_fresh_perm (B.map θ.toEmbedding) (D.map θ.toEmbedding)
    (Dl ∪ supp (𝔸 := 𝔸) zl.1) (by
      rw [Finset.disjoint_map]
      exact hBD)
  set θ' : FinPerm 𝔸 := ρ * θ with hθ'
  have hag : ∀ a ∈ D, θ' a = θ a := fun a ha => by
    rw [hθ', FinPerm.mul_apply]
    exact hρF _ (Finset.mem_map_of_mem _ ha)
  have hB' : Disjoint (B.map θ'.toEmbedding) (Dl ∪ supp (𝔸 := 𝔸) zl.1) := by
    have e : B.map θ'.toEmbedding = (B.map θ.toEmbedding).map ρ.toEmbedding := by
      rw [Finset.map_map]; rfl
    rw [e]; exact hρB
  have hat' := fwdAt_reperm hat hag
  have hR : RoundPool τz (θ' • σr) σl := hat'.round
  -- the thread in the lazy pool, and its frame
  have hlt := hR.pool (θ' t)
  rw [Cfg.pool_smul_node θ' ht, Option.map_some, Tree.bind_node] at hlt
  have hsafeL := hsafe (θ' t) k₀ (θ' • v₀) _ (θ' • p) hlt
  obtain ⟨el, hbjl, hjl⟩ := hFl.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hlt))
  rw [Cfg.part_thr_of hlt] at hjl
  -- the real action, renamed
  obtain ⟨O, hO, hres, hBsub, hBw⟩ := Machine.ActStep.smul H.back.equiv θ' hact
  have hjθ := NomSepAlg.join_smul θ' hj
  have hj'θ := NomSepAlg.join_smul θ' hj'
  have hBv : Disjoint (B.map θ'.toEmbedding) (supp (𝔸 := 𝔸) (θ' • v₀)) := by
    rw [← map_supp, Finset.disjoint_map]
    exact Finset.disjoint_of_subset_right hvs (hBD.mono_right hsD)
  have hBel : Disjoint (B.map θ'.toEmbedding) (supp (𝔸 := 𝔸) el.1) := by
    refine hB'.mono_right (Finset.subset_union_right.trans' ?_)
    rw [hW _ _ _ hjl.1]
    exact Finset.subset_union_right
  obtain ⟨w₂', O₂, hjw₂, hO₂, hres₂⟩ := (H.back.loc ⟨k₀, θ' • v₀⟩).move hsafeL hjθ.1 hO hres hBsub
    (by rw [ActSig.supp_act]; exact hBv) hBw hj'θ hjl.1 hBel
  -- the names made are names of the new state of the thread or of the result
  have hBsub' : B.map θ'.toEmbedding ⊆ supp (𝔸 := 𝔸) (θ' • b, w₂') := by
    intro a ha
    have h1 := hBsub ha
    have hz : supp (𝔸 := 𝔸) (θ' • e).1 ⊆ supp (𝔸 := 𝔸) (θ' • z₀).1 := by
      rw [hW _ _ _ hjθ.1]; exact Finset.subset_union_right
    rw [supp_prod] at h1 ⊢
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ ?_
      rw [hW _ _ _ hjw₂]
      rw [hW _ _ _ hj'θ] at h1
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact Finset.mem_union_left _ h1
      · exact absurd (hz h1) (Finset.disjoint_left.1 hBw ha)
  have hactl : M.ActStep ⟨k₀, θ' • v₀⟩ zl.1 (B.map θ'.toEmbedding) (θ' • b) w₂' :=
    ⟨O₂, hO₂, hres₂, hBsub', hB'.mono_right Finset.subset_union_right⟩
  have hstl := Step.base (sem := sem) hlt hbjl hjl hactl hjw₂
  have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
      (Dl ∪ (supp (𝔸 := 𝔸) zl.1 ∪ supp (𝔸 := 𝔸) (θ' • b, w₂')) ∪ supp zl.1,
        σl.setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • θ' • b)) fun z => Tree.ret (τz z))
          (θ' • h', (θ' • p).2), Sum.inl x) :=
    EStep.mk hFl hstl hB'
  -- the real thread could do its action alone
  have hsafeR : M.step ⟨k₀, v₀⟩ p.1 ≠ none := fun e0 => hsafeL (by
    have := H.back.equiv θ' ⟨k₀, v₀⟩ p.1
    rw [e0] at this
    exact this)
  have hs'σ := hs.supports_made hW H.back.noInv H.back.pers hsσ (fun k' v' κ' p' hp' => by
    obtain ⟨h2, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hp'))
    cases Tree.node_act_inj h2
    exact ⟨hsafeR, Finset.disjoint_of_subset_right hvs (hBD.mono_right hsD)⟩)
  obtain ⟨-, -, -, hBs, -⟩ := hact
  have hround : RoundPool τz (θ' • σr.setThr t (κ₀ b) (h', p.2))
      (σl.setThr (θ' t) (Tree.bind (θ' • κ₀ (θ'⁻¹ • θ' • b)) fun z => Tree.ret (τz z))
        (θ' • h', (θ' • p).2)) := by
    rw [Cfg.smul_setThr]
    refine ⟨fun a => ?_, fun a => hR.out a, hR.tok, hR.rest⟩
    show ((σl.pool.insert (θ' t) _).val a) = (((θ' • σr).pool.insert (θ' t) _).val a).map _
    by_cases ha : a = θ' t
    · subst ha
      rw [FMap.val_insert_self, FMap.val_insert_self, inv_smul_smul]
      rfl
    · rw [FMap.val_insert_of_ne _ ha, FMap.val_insert_of_ne _ ha]
      exact hR.pool a
  exact ⟨θ', _, _, hstL, rfl, fun a ha _ => hag a ha,
    fwdAt_step_names H hat' hF hs hd hFl hstl hB' hsafe hout (s ∪ B)
      (Finset.union_subset (hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (fun a ha => Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (hBs ha)))))
      hs'σ
      (fun a ha => by
        rcases Finset.mem_union.1 ha with ha | ha
        · rw [hag a (hsD ha)]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsθ a ha))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (hBsub' (Finset.mem_map_of_mem _ ha)))))
      hround (BackPool.of_th hat'.rest rfl) ⟨hat'.tbl.lk, hat'.tbl.th⟩⟩

end

end SSA.Vf590ad4c.SC.Pool
