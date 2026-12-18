module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdStepRet.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepLem.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdPriv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepRet.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V086d6bf5.SC.Pool (fwd_step_keys fwd_step_slotFree fwdk_keyFree fwdk_keys_of)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdStep_ret (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr TreeIsRet := by
  intro H θ pre gh x D σr σr' q t B N z c p l hat hF hs hd ht hK _hck _hsafe hout
  obtain ⟨v, rfl⟩ := hK
  have hW := H.back.w1
  have hstR : (sys M sem (Env.goOn M sem E F d)).step (D, σr, q) (D ∪ N ∪ supp z.1, σr', q) :=
    EStep.mk hF hs hd
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hs0 := hs
  cases hs0 with
  | base ht' => rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | fork ht' => rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | stop ht' => rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | stopRest ht' =>
    rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | join ht' => rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | detach ht' =>
    rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | newlock ht' =>
    rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | acquire ht' =>
    rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | release ht' =>
    rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | destroy ht' =>
    rw [ht] at ht'; exact absurd (Prod.mk.inj (Option.some.inj ht')).1 (Tree.ret_ne_node _ _ _)
  | @ret zv p' ht' =>
  rw [ht] at ht'
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj ht')
  obtain rfl := Tree.ret_inj h1
  clear ht' h1
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hR : RoundPool τz (θ • σr) σl := hat.round
  -- the thread in the lazy pool
  have hlt : σl.pool.val (θ t) = some (Tree.ret (τz (θ • v)), θ • p) := by
    rw [hR.pool (θ t), Cfg.smul_pool, FMap.smul_val_of_some θ ht]
    show some (Tree.bind (θ • (Tree.ret v : Tree (thrSigF 𝔸 Fml S).R Zr))
      (fun z => Tree.ret (τz z)), θ • p) = _
    rw [Tree.smul_ret, Tree.ret_bind]
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hstl : Step M sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) (θ t) ∅ ∅
      ((σl.dropThr (θ t)).putOut (θ t) (τz (θ • v)) (θ • p)) := Step.ret hlt
  have hstL : (sys M sem (Env.lazyOf M sem E G Rs F)).step (Dl, σl, Sum.inl x)
      (Dl ∪ ∅ ∪ supp zl.1, (σl.dropThr (θ t)).putOut (θ t) (τz (θ • v)) (θ • p), Sum.inl x) :=
    EStep.mk hFl hstl (Finset.disjoint_empty_left _)
  have hDl : Dl ⊆ Dl ∪ ∅ ∪ supp zl.1 := Finset.subset_union_left.trans Finset.subset_union_left
  -- the real pool after the step, renamed
  have hσr' : θ • ((σr.dropThr t).putOut t v p) =
      ((θ • σr).dropThr (θ t)).putOut (θ t) (θ • v) (θ • p) := by
    rw [Cfg.smul_putOut, Cfg.smul_dropThr]
  refine ⟨θ, gh, _, hstL, rfl, fun _ _ _ => rfl, ?_⟩
  refine
    { fixG := hat.fixG
      gKnown := hat.gKnown.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      names := ⟨s, hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left),
        by have := hs.supports hW hsσ; rwa [Finset.union_empty] at this, hsq,
        fun a ha => hDl (hsθ a ha)⟩
      restOut := hat.restOut
      st := rfl
      env := hat.env
      round := ?_
      proph := hat.proph
      every := hat.every
      rest := ⟨hat.rest.pool, hat.rest.tok, hat.rest.out, hat.rest.rest⟩
      tbl := ⟨hat.tbl.lk, hat.tbl.th⟩
      restTbl := hat.restTbl
      dirty := hat.dirty
      preFst := hat.preFst
      thPriv := hat.thPriv
      prodR := hat.prodR
      phase := ?_
      libFree := hat.libFree
      tkFree := hat.tkFree
      gFree := hat.gFree
      keyFree := fwdk_keyFree (fwd_step_keys hstl) hat.keyFree (Finset.disjoint_empty_left _)
      slotFree := fwd_step_slotFree hstl hFl (fwdk_keys_of hat.keyFree) hat.slotFree
        (Finset.disjoint_empty_left _)
      privTk := hat.privTk
      freeSeen := hat.freeSeen
      freeWait := hat.freeWait
      pcFreeL := hat.pcFreeL
      slotPriv := fwd_step_slotFree hstl hFl hat.priv_keys hat.slotPriv
        (Finset.disjoint_empty_left _)
      privLk := hat.privLk
      privTh := hat.privTh
      cpHeld := hat.cpHeld
      knownL := Known.step hW hat.knownL hstL
      knownR := Known.step hW hat.knownR hstR
      fitL := let ⟨z', hz', _⟩ := hstl.fitsAt hFl; ⟨z', hz'⟩
      fitR := let ⟨z', hz', _⟩ := hs.fitsAt hF; ⟨z', hz'⟩ }
  · -- the pool of the round
    show RoundPool τz (θ • ((σr.dropThr t).putOut t v p)) _
    rw [hσr']
    refine ⟨fun a => ?_, fun a => ?_, hR.tok, hR.rest⟩
    · show (σl.pool.erase (θ t)).val a = (((θ • σr).pool.erase (θ t)).val a).map _
      by_cases ha : a = θ t
      · subst ha; simp [-Cfg.smul_out]
      · rw [FMap.val_erase_of_ne _ ha, FMap.val_erase_of_ne _ ha]
        exact hR.pool a
    · show (σl.out.insert (θ t) (τz (θ • v), θ • p)).val a =
        (((θ • σr).out.insert (θ t) (θ • v, θ • p)).val a).map _
      by_cases ha : a = θ t
      · subst ha; simp [-Cfg.smul_out]
      · rw [FMap.val_insert_of_ne _ ha, FMap.val_insert_of_ne _ ha]
        exact hR.out a
  · -- the invariants of the lazy side
    rcases hat.phase with ⟨hp, g, sn, hx, hg, hP⟩ | ⟨hp, -, -⟩
    · refine Or.inl ⟨hp, g, sn, hx, hg, ?_⟩
      have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) = g := by rw [hx]; exact shown_start g _ sn
      have hFl' : FitsAt sem σl ((Env.lazyOf M sem E G Rs F).part
          (Sum.inl (LzSt.start S Y g (LibSt.noFree x.env) sn))) zl := by
        show FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y g (LibSt.noFree x.env) sn)) zl
        rw [shown_start]; rw [← hsh]; exact hFl
      have hstP : (sys M sem (Env.lazyOf M sem E G Rs F)).step
          (Dl, σl, Sum.inl (LzSt.start S Y g (LibSt.noFree x.env) sn))
          (Dl ∪ ∅ ∪ supp zl.1, (σl.dropThr (θ t)).putOut (θ t) (τz (θ • v)) (θ • p),
            Sum.inl (LzSt.start S Y g (LibSt.noFree x.env) sn)) :=
        EStep.mk hFl' (Step.ret hlt) (Finset.disjoint_empty_left _)
      exact (PreStart.step_of_free hW H.back.noInv hP (Finset.disjoint_empty_right _) hstP).2
    · -- once the rest has a thread the pool of the round has no result after the step
      exfalso
      have := congrArg (fun m => m.val t) (hout hp)
      simp [Cfg.putOut, FMap.empty] at this

end

end SSA.Vf590ad4c.SC.Pool
