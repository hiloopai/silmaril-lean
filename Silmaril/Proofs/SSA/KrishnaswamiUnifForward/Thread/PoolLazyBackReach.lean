module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackOk.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackReach.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
private theorem bk_step_of {L : SSA.Pool.Env 𝔸 W Fml Z} (v s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q)
    (gh : BkGh 𝔸) (h : (sys M sem L).step v s') : ∃ gh', (bkSys M sem L).step (v, gh) (s', gh') := by
  obtain ⟨D, σ, q⟩ := v
  cases h with
  | mk hf hst hd => exact ⟨_, BkStep.mk (gh := gh) hf hst hd⟩

theorem proof_back_reach_gh (H : BackHyp M sem E fz own G)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    ∀ gh₀ : BkGh 𝔸,
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → ShownAt M sem E G Rs F w.2.2) →
    Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2 →
    BackInvAt M sem E own G Rs F (u, gh₀) →
    PrAt bs (lzOf v.2.2) →
    PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F fz bs gh₀ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F fz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
            (lzOf v.2.2) D'' σ'' x'' := by
  induction hR using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro gh₀ _ _ _ _ _ hpr
    exact ⟨hpr, fun D' σ' x' hB => ⟨gh₀, D', σ', x', Sys.Reach.refl _, hB⟩⟩
  | @head a b hab hbc ih =>
    intro gh₀ hout hsafe hsh hK hI hpr
    have hab' : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach a b := Relation.ReflTransGen.single hab
    have hRb : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach b w →
        (sys M sem (Env.lazyOf M sem E G Rs F)).Reach a w := fun w h => hab'.trans h
    have hKb : Known (Env.lazyOf M sem E G Rs F) b.1 b.2.1 b.2.2 := Known.reach H.w1 hab' hK
    have houta := hout a (Sys.Reach.refl _)
    have houtb := hout b hab'
    -- the transition with a ghost
    obtain ⟨gh₁, htr, hcase⟩ : ∃ gh₁, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (a, gh₀) (b, gh₁) ∧
        ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (a, gh₀) (b, gh₁) ∨
          ∃ acc, (sys M sem (Env.lazyOf M sem E G Rs F)).move a acc b ∧ gh₁ = gh₀) := by
      rcases hab with hs | ⟨acc, hm⟩
      · obtain ⟨gh₁, hs'⟩ := bk_step_of a b gh₀ hs
        exact ⟨gh₁, Or.inl hs', Or.inl hs'⟩
      · exact ⟨gh₀, Or.inr ⟨acc, hm, rfl⟩, Or.inr ⟨acc, hm, rfl⟩⟩
    have hIb : BackInvAt M sem E own G Rs F (b, gh₁) :=
      backInvOk H (a, gh₀) (b, gh₁) htr hK (hsh a (Sys.Reach.refl _)) (hsh b hab')
        (hsafe a (Sys.Reach.refl _)) houta houtb hI
    obtain ⟨hprb, hrun⟩ := ih gh₁ (fun w h => hout w (hRb w h)) (fun w h => hsafe w (hRb w h))
      (fun w h => hsh w (hRb w h)) hKb hIb hpr
    refine ⟨?_, fun D' σ' x' hB => ?_⟩
    · rcases bk_tr_cases htr houta with he | ⟨B, N, l, acc, hm, hl⟩
      · have he' : b.2.2 = a.2.2 := he
        rw [he'] at hprb
        exact hprb
      · exact PrAt.of_move hm hl (_root_.SSA.V6807f849.SC.Pool.BackInv.bdWait hI) hprb
    · have hfin : ∀ D₁ σ₁ x₁, (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach (D', σ', x') (D₁, σ₁, x₁) →
          LzBackT M sem E F fz bs gh₁ b.1 b.2.1 ((Env.lazyOf M sem E G Rs F).part b.2.2)
            (lzOf b.2.2) D₁ σ₁ x₁ →
          ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
            (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
            LzBackT M sem E F fz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
              (lzOf v.2.2) D'' σ'' x'' := by
        intro D₁ σ₁ x₁ h1 hB1
        obtain ⟨gh, D'', σ'', x'', h2, hB2⟩ := hrun D₁ σ₁ x₁ hB1
        exact ⟨gh, D'', σ'', x'', h1.trans h2, hB2⟩
      rcases hcase with hs | ⟨acc, hm, hg⟩
      · obtain ⟨D₁, σ₁, x₁, hB1, hmv⟩ := backStepOk H a.1 a.2.1 a.2.2 gh₀ (b, gh₁) D' σ' x' hB hI hK
          (hsh a (Sys.Reach.refl _)) hs (hsafe a (Sys.Reach.refl _)) houta houtb hprb hIb
        exact hfin D₁ σ₁ x₁ (Sys.Reach.move (hmv false fun h => Bool.noConfusion h)) hB1
      · subst gh₁
        obtain ⟨D₁, σ₁, x₁, hB1, hd⟩ := backMoveOk H a.1 a.2.1 a.2.2 gh₀ acc b D' σ' x' hB hI hK hm
          houta houtb hprb hIb (hsh b hab')
        refine hfin D₁ σ₁ x₁ ?_ hB1
        rcases hd with ⟨-, he⟩ | ⟨h, -⟩ | h
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact Sys.Reach.refl _
        · exact Sys.Reach.step h
        · exact Sys.Reach.move h

theorem proof_back_reach (H : BackHyp M sem E fz own G)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v)
    (hout : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty)
    (hsafe : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1)
    (hsh : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → ShownAt M sem E G Rs F w.2.2)
    (hK : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs F (u, ⟨∅⟩))
    (hpr : PrAt bs (lzOf v.2.2)) :
    PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F fz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F fz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
            (lzOf v.2.2) D'' σ'' x'' :=
  proof_back_reach_gh H hR ⟨∅⟩ hout hsafe hsh hK hI hpr

end

end SSA.Vc314fd3e.SC.Pool
