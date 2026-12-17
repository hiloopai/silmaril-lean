module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepRet.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_backInv_ret (hW : NomSepAlg.W1 𝔸 W) {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {t : 𝔸} {v : Z} {p : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) (hDD : D ⊆ D')
    (ht : σ.pool.val t = some (Tree.ret v, p)) :
    BackInv sem own G gh D' ((σ.dropThr t).putOut t v p) x gL gE := by
  have hst : Step (⟨fun _ _ => none⟩ : Machine 𝔸 S W) sem σ emp t ∅ ∅
      ((σ.dropThr t).putOut t v p) := Step.ret ht
  have hpd : ((σ.dropThr t).putOut t v p).pool.dom ⊆ σ.pool.dom := by
    intro a ha
    simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_erase, Finset.mem_erase] at ha
    exact ha.2
  have hdj : ∀ {A : Finset 𝔸}, Disjoint A σ.pool.dom →
      Disjoint A ((σ.dropThr t).putOut t v p).pool.dom := fun h => h.mono_right hpd
  exact
    { hI with
      libThr := hdj hI.libThr
      conf := by
        obtain ⟨s, hs, hsd⟩ := hI.conf
        refine ⟨s, ?_, hsd⟩
        have := hst.supports hW hs
        rwa [Finset.union_empty] at this
      cpTh := fun a ha hp => by
        obtain ⟨h1, h2⟩ := hI.cpTh a ha hp
        exact ⟨fun h => h1 (hpd h), h2⟩
      deadThr := fun a ha => by
        obtain ⟨h1, h2⟩ := hI.deadThr a ha
        exact ⟨fun h => h1 (hpd h), h2⟩
      pcD := hI.pcD.trans hDD
      tsOld := fun s c p' hs => by
        by_cases h : s = t
        · subst h
          simp [Cfg.putOut, Cfg.dropThr] at hs
        · simp only [Cfg.putOut, Cfg.dropThr, FMap.val_erase_of_ne _ h] at hs
          exact hI.tsOld s c p' hs
      privThr := hdj hI.privThr
      restThr := Finset.disjoint_left.2 fun a ha ha' => by
        rcases Finset.mem_union.1 ha' with h | h
        · exact Finset.disjoint_left.1 hI.restThr ha (Finset.mem_union_left _ (hpd h))
        · exact Finset.disjoint_left.1 hI.restThr ha (Finset.mem_union_right _ h)
      libPrivThr := hdj hI.libPrivThr }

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
      dirtyTh := hat.dirtyTh
      heap := fwd_heap_congr (σa := θ • σr) (σb := σl) rfl rfl hat.heap
      phase := ?_
      libFree := hat.libFree
      tkFree := hat.tkFree
      gFree := hat.gFree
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
      · subst ha; simp
      · rw [FMap.val_erase_of_ne _ ha, FMap.val_erase_of_ne _ ha]
        exact hR.pool a
    · show (σl.out.insert (θ t) (τz (θ • v), θ • p)).val a =
        (((θ • σr).out.insert (θ t) (θ • v, θ • p)).val a).map _
      by_cases ha : a = θ t
      · subst ha; simp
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
      simp [Cfg.putOut] at this

end

end SSA.V15c66f83.SC.Pool
