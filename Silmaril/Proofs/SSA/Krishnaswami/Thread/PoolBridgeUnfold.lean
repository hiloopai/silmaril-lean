module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeUnfold.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeUnfold.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section RunLe

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem RunLe.proof_trans (h : RunLe M sem E G u v) (h' : RunLe M sem E G v w) : RunLe M sem E G u w where
  reach u' hr := by
    obtain ⟨π, v', hπ, hv, hq, hσ⟩ := h.reach u' hr
    obtain ⟨π', w', hπ', hw, hq', hσ'⟩ := h'.reach v' hv
    refine ⟨π' * π, w', fun a ha => ?_, hw, ?_, fun hemp => ?_⟩
    · rw [FinPerm.mul_apply, hπ a ha, hπ' a ha]
    · rw [hq', hq, mul_smul]
    · have e := hσ hemp
      rw [hσ' (by rw [e, Cfg.smul_pool, FMap.smul_dom, hemp, Finset.map_empty]), e, mul_smul]
  div u' hr hd := by
    obtain ⟨π, v', hπ, hv, hq, hd'⟩ := h.div u' hr hd
    obtain ⟨π', w', hπ', hw, hq', hd''⟩ := h'.div v' hv hd'
    refine ⟨π' * π, w', fun a ha => ?_, hw, ?_, hd''⟩
    · rw [FinPerm.mul_apply, hπ a ha, hπ' a ha]
    · rw [hq', hq, mul_smul]
  inf hi := h'.inf (h.inf hi)

theorem RunLe.proof_of_reach (h : (sys M sem E).Reach v u) : RunLe M sem E G u v where
  reach u' hr := ⟨1, u', fun _ _ => rfl, h.trans hr, (one_smul _ _).symm, fun _ => (one_smul _ _).symm⟩
  div u' hr hd := ⟨1, u', fun _ _ => rfl, h.trans hr, (one_smul _ _).symm, hd⟩
  inf hi := Sys.Inf.of_reach h hi

theorem RunLe.proof_catch (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hG : G ⊆ u.1)
    (hK : Known E u.1 u.2.1 u.2.2) (hπ : ∀ a ∈ G, π a = a) :
    RunLe M sem E G u (Dp, π • u.2.1, π • u.2.2) where
  reach u' hr := by
    obtain ⟨π', Dp', hπ', -, -, hr'⟩ := catch_reach hW hE hsem hN (Dp := Dp) hG hK hπ hr
    exact ⟨π', _, hπ', hr', rfl, fun _ => rfl⟩
  div u' hr hd := by
    obtain ⟨π', Dp', hπ', hG', hK', hr'⟩ := catch_reach hW hE hsem hN (Dp := Dp) hG hK hπ hr
    exact ⟨π', _, hπ', hr', rfl, catch_div hW hE hsem hN hG' hK' hπ' hd⟩
  inf hi := catch_inf hW hE hsem hN hG hK hπ hi

theorem PoolLe.proof_runLe {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : PoolLe M sem E D σ σ' q) : RunLe M sem E G (D, σ, q) (D, σ', q) where
  reach := by
    rintro ⟨D', σf, q'⟩ hr
    by_cases hemp : σf.pool.dom = ∅
    · obtain ⟨-, D'', hr'⟩ := h.ends σf q' ⟨hemp, D', hr⟩
      exact ⟨1, (D'', σf, q'), fun _ _ => rfl, hr', (one_smul _ _).symm,
        fun _ => (one_smul _ _).symm⟩
    · obtain ⟨D'', σ'', hr'⟩ := h.covers q' ⟨D', σf, hr⟩
      exact ⟨1, (D'', σ'', q'), fun _ _ => rfl, hr', (one_smul _ _).symm,
        fun he => (hemp he).elim⟩
  div := by
    rintro ⟨D', σf, q'⟩ hr hd
    obtain ⟨D'', σ'', hr', hd'⟩ := h.divAt q' ⟨D', σf, hr, hd⟩
    exact ⟨1, (D'', σ'', q'), fun _ _ => rfl, hr', (one_smul _ _).symm, hd'⟩
  inf := h.infs

variable {D : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem RunLe.proof_ends (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RunLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂))
    (hemp : σ₂.pool.dom = ∅) : Ends M sem E D σ' q σ₂ q₂ := by
  obtain ⟨π, ⟨Dv, σv, qv⟩, hπ, hrv, hq, hσ⟩ := h.reach _ hr
  obtain rfl : qv = π • q₂ := hq
  obtain rfl : σv = π • σ₂ := hσ hemp
  exact Ends.rename hE hsem hK' hπ
    ⟨by rw [Cfg.smul_pool, FMap.smul_dom, hemp, Finset.map_empty], Dv, hrv⟩

theorem RunLe.proof_covers (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RunLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂)) :
    Covers M sem E D σ' q q₂ := by
  obtain ⟨π, ⟨Dv, σv, qv⟩, hπ, hrv, hq, -⟩ := h.reach _ hr
  obtain rfl : qv = π • q₂ := hq
  exact Covers.rename hE hsem hK' hπ ⟨Dv, σv, hrv⟩

theorem RunLe.proof_divAt (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RunLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂))
    (hd : (sys M sem E).Div (D₂, σ₂, q₂)) : DivAt M sem E D σ' q q₂ := by
  obtain ⟨π, ⟨Dv, σv, qv⟩, hπ, hrv, hq, hd'⟩ := h.div _ hr hd
  obtain rfl : qv = π • q₂ := hq
  exact DivAt.rename hE hsem hK' hπ ⟨Dv, σv, hrv, hd'⟩

end RunLe

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_seg_keeps {E : Env 𝔸 W Fml X} {t : 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {k : Tok 𝔸 Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (segSys M sem E t).Reach u u')
    (ht : ∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W), u.2.1.pool.val t = some (c, (h, k)))
    (hSp : StopOk sem Sp (u.2.1.tok.val t)) :
    (∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W), u'.2.1.pool.val t = some (c, (h, k))) ∧
      StopOk sem Sp (u'.2.1.tok.val t) := by
  induction h with
  | refl => exact ⟨ht, hSp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨⟨c₀, h₀, hc₀⟩, hSp₀⟩ := ih
    rcases hbc with hs | ⟨acc, hm⟩
    · obtain ⟨k', v, κ, p', z, B, N, hc, -, hst, -, -, -⟩ := hs
      obtain ⟨e, z', r, w', h', -, -, -, -, -, e'⟩ := hst.base_inv hc
      obtain rfl : p' = (h₀, k) := (Prod.mk.inj (Option.some.inj (hc.symm.trans hc₀))).2
      rw [e']
      exact ⟨⟨κ r, h', FMap.val_insert_self _ _ _⟩, hSp₀⟩
    · obtain ⟨Db, σb, qb⟩ := b
      obtain ⟨Dc, σc, qc⟩ := c
      refine ⟨⟨c₀, h₀, ?_⟩, ?_⟩
      · rw [show σc.pool = σb.pool from move_pool (M := M) hm]
        exact hc₀
      · cases hm with
        | mk hF _ hmv _ _ =>
          rw [hmv.tok_of hF.out (FMap.mem_dom_of_eq_some hc₀)]
          exact hSp₀

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : TEqRel 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml}
  {o : Option Fml}

open Pool in
theorem TEqF.proof_at_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqF sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) :
    RunLe M sem E D u₁ (D, Cfg.one T t c' p o, q) := by
  obtain ⟨D₁, σ₁, q₁⟩ := u₁
  obtain ⟨c₁, p₁, e, ht₁, hce⟩ := he
  have hs : M.SafeD sem (fun _ => Set.univ) Sp D₀ c p :=
    hF.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeD sem (fun _ => Set.univ) Sp D₀ c' p :=
    hF.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  obtain ⟨z₀, hK, hK', ht, ht', hh, hF₀, hf, hN, hq⟩ := one_start hsem
    (hs.supports.mono (Finset.coe_subset.2 hD)) (hs'.supports.mono (Finset.coe_subset.2 hD)) hS hfit
  -- the token of `t` and what the table says of it are those of the start
  obtain ⟨⟨c₁₀, h₁, ht₁₀⟩, hSp₁⟩ := proof_seg_keeps (k := p.2) hr ⟨c, p.1, ht⟩
    (show StopOk sem Sp ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t) by
      rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t = o from tokOne_val_self t o]
      exact hSp)
  obtain ⟨rfl, rfl⟩ : c₁ = c₁₀ ∧ p₁ = (h₁, p.2) :=
    Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₁₀))
  have hF₀' : FitsAt sem ((Cfg.one T t c' p o).hole t p.2) (E.part q) z₀ := by rw [hh]; exact hF₀
  have kn := hK.seg hsem ht hF₀
  have kn' : AKnown (S := S) (E.seg S sem) D (Tree.cut c') p.1
      ((Cfg.one T t c p o).hole t p.2, q, z₀) := by
    rw [← hh]
    exact hK'.seg hsem ht' hF₀'
  -- the pool of `c'` comes to a related end, and both ends are safe
  obtain ⟨B, B', N, e', c₁', π, Dp, hsub, -, ⟨hER, hse, hse'⟩, hce', hK₁, hK₂, hπ, hreach⟩ :=
    end_rel (ρ := fun G e e' h' => EndRel sem R Q Sp G e e' (h', p.2) ∧
        (∀ tt : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr tt →
          M.SafeD sem (fun _ => Set.univ) Sp G tt.1 (h', p.2)) ∧
        ∀ tt : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e' = Sum.inr tt →
          M.SafeD sem (fun _ => Set.univ) Sp G tt.1 (h', p.2))
      hW hE hI hsem hK ht hK' ht' hh hF₀ hf
      (fun B N e h₂ s₁ hx F => by
        obtain ⟨B', e', hx', hd, hER⟩ := hF.seg.left.exits _ D _ hD hN hq hf B N e h₂ s₁ hx F
        obtain ⟨D', hD', -, hsafe⟩ := SafeD.aexits (τ := p.2) hI hW hx rfl kn hD hs
        obtain ⟨D'', hD'', -, hsafe'⟩ := SafeD.aexits (τ := p.2) hI hW hx' rfl kn' hD hs'
        refine ⟨B', e', hx', hd, hER, fun tt et => (hsafe tt et).1.weaken (hD'.trans ?_)
          (fun _ _ _ => subset_rfl) (fun _ _ h => hSpm h), fun tt et =>
          (hsafe' tt et).1.weaken (hD''.trans ?_) (fun _ _ _ => subset_rfl) (fun _ _ h => hSpm h)⟩
        · intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto
        · intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto)
      hr ht₁ hce ∅
  have hDD₁ : D ⊆ D₁ := (Finset.subset_union_left.trans Finset.subset_union_left).trans hsub
  have hfin : RunLe M sem E D (Dp, π • σ₁.setThr t c₁' (h₁, p.2), π • q₁)
      (D, Cfg.one T t c' p o, q) := RunLe.proof_of_reach hreach
  have hc₁s := (Cfg.supports_thr hK₁.pool ht₁).2.1
  have hc₁s' := (Cfg.supports_thr hK₂.pool
    (show (σ₁.setThr t c₁' (h₁, p.2)).pool.val t = some (c₁', (h₁, p.2)) from
      FMap.val_insert_self _ _ _)).2.1
  rcases hER with ⟨x, rfl, rfl⟩ | ⟨tt, tt', k, v, κ, κ', rfl, rfl, etc, etc', hNR⟩
  · -- an exit: the two pools are the same
    obtain rfl : c₁ = c₁' := Tree.cut_ret_inj hc₁s hc₁s' hce hce'
    have eσ : σ₁.setThr t c₁ (h₁, p.2) = σ₁ :=
      Cfg.eq_of_hole (k := p.2) (k' := p.2) (Cfg.hole_setThr σ₁ t p.2 c₁ (h₁, p.2))
        (FMap.val_insert_self _ _ _) ht₁
    rw [eσ] at hfin
    exact (RunLe.proof_catch (u := (D₁, σ₁, q₁)) hW hE hsem hK.env hDD₁ hK₁ hπ).proof_trans hfin
  · -- a thread node: (P4) at the node, and (P3) at the pool of the end
    obtain rfl : c₁ = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
      (Tree.cut_eq_ret hc₁s hce).trans etc
    obtain rfl : c₁' = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' :=
      (Tree.cut_eq_ret hc₁s' hce').trans etc'
    have hle : LeS M sem Sp (D ∪ N ∪ (B ∪ B'))
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2) :=
      LeS.thr hW hM hE hI hsem (fun _ _ h => hSpm h) (etc ▸ hse tt rfl) (etc' ▸ hse' tt' rfl)
        (fun r m G' p' hg => hR _ _ _ _ _ _ (EndMode.stop_mono sem hSpm m) (hNR r m G' p' hg))
    have hG₂ : D ∪ N ∪ (B ∪ B') ⊆ D₁ ∪ B' := by
      intro a ha
      have := @hsub a
      simp only [Finset.mem_union] at ha this ⊢
      tauto
    have hgood : Pool.Good M sem D₁ σ₁ (E.part q₁) := by
      obtain ⟨_, hr', rfl⟩ := (segSys_le (M := M) (sem := sem) E t).reach rfl hr
      exact Good.reach hr' (good_one_of_safeD hs hD hSp hfit)
    have hP := hle.poolLe hW hM hE hI hsem hG₂ ht₁ (hK₁.mono Finset.subset_union_left)
      (hgood.mono Finset.subset_union_left) hSp₁
    have h1 : RunLe M sem E D (D₁, σ₁, q₁) (D₁ ∪ B', σ₁, q₁) := by
      have := RunLe.proof_catch (M := M) (sem := sem) (u := (D₁, σ₁, q₁)) hW hE hsem hK.env
        (Dp := D₁ ∪ B') (π := 1) hDD₁ hK₁ (fun _ _ => rfl)
      simpa only [one_smul] using this
    have hK₂' : Pool.Known E (D₁ ∪ B')
        (σ₁.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2)) q₁ :=
      hK₂.mono (by
        intro a ha
        have := @hsub a
        simp only [Finset.mem_union] at ha this ⊢
        tauto)
    have h3 := RunLe.proof_catch (M := M) (sem := sem)
      (u := (D₁ ∪ B', σ₁.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2),
        q₁)) hW hE hsem hK.env (Dp := Dp) (hDD₁.trans Finset.subset_union_left) hK₂' hπ
    exact ((h1.proof_trans hP.proof_runLe).proof_trans h3).proof_trans hfin

open Pool in
theorem TEqF.proof_le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqF sem R Q Sp D₀ c c' p) : LeS M sem Sp D₀ c c' p := by
  have hs : M.SafeD sem (fun _ => Set.univ) Sp D₀ c p :=
    hF.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeD sem (fun _ => Set.univ) Sp D₀ c' p :=
    hF.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have key : ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
      (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D₀ ⊆ D → Start E D T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      (∀ σ₂ q₂, Ends M sem E D (Cfg.one T t c p o) q σ₂ q₂ →
        Ends M sem E D (Cfg.one T t c' p o) q σ₂ q₂) ∧
      (∀ q₂, Covers M sem E D (Cfg.one T t c p o) q q₂ →
        Covers M sem E D (Cfg.one T t c' p o) q q₂) ∧
      (∀ q₂, DivAt M sem E D (Cfg.one T t c p o) q q₂ →
        DivAt M sem E D (Cfg.one T t c' p o) q q₂) ∧
      (Infs M sem E D (Cfg.one T t c p o) q → Infs M sem E D (Cfg.one T t c' p o) q) := by
    intro E _ D q t T o hD hS hSp hfit
    obtain ⟨hin₁, hin₂, hin₃⟩ := hF.pool_in_seg hW hE hI hsem hD hS hfit
    have hK' : Pool.Known E D (Cfg.one T t c' p o) q :=
      hS.known (hs'.supports.mono (Finset.coe_subset.2 hD))
    have hcatch := fun {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
        (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) =>
      hF.proof_at_end hW hM hE hI hsem hR hSpm hD hS hSp hfit hr he
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro σ₂ q₂ ⟨hemp, D₂, hr⟩
      rcases reach_seg (t := t) hr rfl with ⟨-, hone⟩ | ⟨u₁, hseg, he, hr'⟩
      · exact (Finset.singleton_ne_empty t (hone.symm.trans hemp)).elim
      · exact (hcatch hseg he).proof_ends hE hsem hK' hr' hemp
    · rintro q₂ ⟨D₂, σ₂, hr⟩
      rcases reach_seg (t := t) hr rfl with ⟨hseg, -⟩ | ⟨u₁, hseg, he, hr'⟩
      · exact hin₁ _ _ _ hseg
      · exact (hcatch hseg he).proof_covers hE hsem hK' hr'
    · rintro q₂ ⟨D₂, σ₂, hr, hd⟩
      rcases reach_seg (t := t) hr rfl with ⟨hseg, hone⟩ | ⟨u₁, hseg, he, hr'⟩
      · rcases div_seg (t := t) hd hone with hd' | ⟨⟨D₁, σ₁, q₁⟩, hseg', hq, he, hd'⟩
        · exact hin₂ _ _ _ hseg hd'
        · obtain rfl : q₁ = q₂ := hq
          exact (hcatch (hseg.trans hseg') he).proof_divAt hE hsem hK' (Sys.Reach.refl _) hd'
      · exact (hcatch hseg he).proof_divAt hE hsem hK' hr' hd
    · intro hi
      rcases inf_seg (t := t) hi rfl with hi' | ⟨u₁, hseg, he, hi'⟩
      · exact hin₃ hi'
      · exact (hcatch hseg he).inf hi'
  exact ⟨hs, hs', fun E _ D q t T o hD hS hSp hfit σ₂ q₂ => (key E D q t T o hD hS hSp hfit).1 σ₂ q₂,
    fun E _ D q t T o hD hS hSp hfit q₂ => (key E D q t T o hD hS hSp hfit).2.1 q₂,
    fun E _ D q t T o hD hS hSp hfit q₂ => (key E D q t T o hD hS hSp hfit).2.2.1 q₂,
    fun E _ D q t T o hD hS hSp hfit => (key E D q t T o hD hS hSp hfit).2.2.2⟩

end Machine

end SSA
