module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRTEq.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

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

section StuckLe

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem StuckLe.proof_trans (h : StuckLe M sem E G u v) (h' : StuckLe M sem E G v w) :
    StuckLe M sem E G u w := by
  intro u' hr hne hd
  obtain ⟨π, v', hπ, hv, hq, hne', hd'⟩ := h u' hr hne hd
  obtain ⟨π', w', hπ', hw, hq', hne'', hd''⟩ := h' v' hv hne' hd'
  refine ⟨π' * π, w', fun a ha => ?_, hw, ?_, hne'', hd''⟩
  · rw [FinPerm.mul_apply, hπ a ha, hπ' a ha]
  · rw [hq', hq, mul_smul]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem StuckLe.proof_of_reach (h : (sys M sem E).Reach v u) : StuckLe M sem E G u v :=
  fun u' hr hne hd => ⟨1, u', fun _ _ => rfl, h.trans hr, (one_smul _ _).symm, hne, hd⟩

theorem StuckLe.proof_catch (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hG : G ⊆ u.1)
    (hK : Known E u.1 u.2.1 u.2.2) (hπ : ∀ a ∈ G, π a = a) :
    StuckLe M sem E G u (Dp, π • u.2.1, π • u.2.2) := by
  rintro u' hr hne ⟨Dd, hd⟩
  obtain ⟨π', Dp', hπ', -, -, hr'⟩ := catch_reach hW hE hsem hN (Dp := Dp) hG hK hπ hr
  refine ⟨π', _, hπ', hr', rfl, ?_, Dd.map π'.toEmbedding, dead_smul hE hsem hN hπ' hd⟩
  show (π' • u'.2.1).pool.dom ≠ ∅
  rw [Cfg.smul_pool, FMap.smul_dom]
  exact fun e => hne (Finset.map_eq_empty.1 e)

variable {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem proof_stuckLe_of (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q)
    (h : ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q') :
    StuckLe M sem E G (D, σ, q) (D, σ', q) := by
  rintro ⟨D', σf, q'⟩ hr hne ⟨Dd, hd⟩
  obtain ⟨D'', σ'', hr', hne', hd'⟩ :=
    h q' ⟨D', σf, hr, hne, dead_names hW hE hsem (Known.reach hW hr hK) hd⟩
  exact ⟨1, (D'', σ'', q'), fun _ _ => rfl, hr', (one_smul _ _).symm, hne', D'', hd'⟩

theorem StuckLe.proof_stuckAt (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : StuckLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂))
    (hne : σ₂.pool.dom ≠ ∅) (hd : (sys M sem E).Dead (D₂, σ₂, q₂)) :
    StuckAt M sem E D σ' q q₂ := by
  obtain ⟨π, ⟨Dv, σv, qv⟩, hπ, hrv, hq, hnev, Dd, hdv⟩ := h _ hr hne ⟨D₂, hd⟩
  obtain rfl : qv = π • q₂ := hq
  exact StuckAt.rename hW hE hsem hK' hπ
    ⟨Dv, σv, hrv, hnev, dead_names hW hE hsem (Known.reach hW hrv hK') hdv⟩

end StuckLe

section Thr

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem LeR.proof_thr (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hle : ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
      Gives sem G p k v r m G' p' → LeR M sem (m.stop sem Sp) G' (κ r) (κ' r) p') :
    LeR M sem Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p := by
  by_cases hk : k = .fork
  · subst hk
    obtain ⟨P, Qf⟩ : Fml × Fml := v
    exact LeR.fork hW hM hE hI hsem (hs.validRuns (fun _ _ _ => subset_rfl) hSpm)
      (hs'.validRuns (fun _ _ _ => subset_rfl) hSpm)
      (fun a ha pc pp hpc hj => hle (Sum.inr PUnit.unit) (.child Qf) (insert a G) pc
        ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)
      (fun a ha pc pp pp' hpc hj hj' => hle (Sum.inl a) .main (insert a G) pp'
        ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inr ⟨rfl, rfl, hj'⟩⟩)
  · exact LeR.node hW hM hE hI hsem (a := (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act))
      (Q := givesPost sem G p k v) givesPost_mono hSpm
      (sd := G) (fun π hπ r => Tree.smul_sub_of_supports hs.supports hπ r)
      (fun π hπ r => Tree.smul_sub_of_supports hs'.supports hπ r) subset_rfl
      (safeD_op_givesRev hk hs)
      (fun D' r p' _ _ ⟨G', hG', hg⟩ => (hle r .main G' p' hg).mono hG')

end Thr

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Head.proof_triv_flip
    {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {a b : Tree (thrSigF 𝔸 Fml S).R X} (h : Head Rt Eq a b) :
    Head (fun _ _ => True) Eq b a := by
  cases h with
  | ret h => exact .ret h.symm
  | node _ => exact .node fun _ => trivial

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
theorem TEqFRev.proof_at_end_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p →
      LeSRev M sem Sp D c c' p ∧ ShowsStuckS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) :
    StuckLe M sem E D u₁ (D, Cfg.one T t c' p o, q) := by
  obtain ⟨D₁, σ₁, q₁⟩ := u₁
  obtain ⟨c₁, p₁, e, ht₁, hce⟩ := he
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c p :=
    hF.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c' p :=
    hF.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  obtain ⟨z₀, hK, hK', ht, ht', hh, hF₀, hf, hN, hq⟩ := one_start hsem
    (hs.supports.mono (Finset.coe_subset.2 hD)) (hs'.supports.mono (Finset.coe_subset.2 hD)) hS hfit
  -- the token of `t` and what the table says of it are those of the start
  obtain ⟨⟨c₁₀, h₁, ht₁₀⟩, hSp₁⟩ := seg_keeps (k := p.2) hr ⟨c, p.1, ht⟩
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
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2)) ∧
        ∀ tt : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e' = Sum.inr tt →
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2))
      hW hE hI hsem hK ht hK' ht' hh hF₀ hf
      (fun B N e h₂ s₁ hx F => by
        obtain ⟨B', e', hx', hd, hER⟩ := hF.seg.left.exits _ D _ hD hN hq hf B N e h₂ s₁ hx F
        obtain ⟨D', hD', -, hsafe⟩ := SafeDRev.aexits (τ := p.2) hI hW hx rfl kn hD hs
        obtain ⟨D'', hD'', -, hsafe'⟩ := SafeDRev.aexits (τ := p.2) hI hW hx' rfl kn' hD hs'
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
  have hfin : StuckLe M sem E D (Dp, π • σ₁.setThr t c₁' (h₁, p.2), π • q₁)
      (D, Cfg.one T t c' p o, q) := StuckLe.proof_of_reach hreach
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
    exact (StuckLe.proof_catch (u := (D₁, σ₁, q₁)) hW hE hsem hK.env hDD₁ hK₁ hπ).proof_trans hfin
  · -- a thread node: (P4) at the node, and (P3) at the pool of the end
    obtain rfl : c₁ = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
      (Tree.cut_eq_ret hc₁s hce).trans etc
    obtain rfl : c₁' = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' :=
      (Tree.cut_eq_ret hc₁s' hce').trans etc'
    have hle : LeSRev M sem Sp (D ∪ N ∪ (B ∪ B'))
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2) :=
      LeSRev.thr hW hM hE hI hsem (fun _ _ h => hSpm h) (etc ▸ hse tt rfl) (etc' ▸ hse' tt' rfl)
        (fun r m G' p' hg =>
          (hR _ _ _ _ _ _ (EndMode.stop_mono sem hSpm m) (hNR r m G' p' hg)).1)
    have hleR : LeR M sem Sp (D ∪ N ∪ (B ∪ B'))
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2) :=
      LeR.proof_thr hW hM hE hI hsem (fun _ _ h => hSpm h) (etc ▸ hse tt rfl) (etc' ▸ hse' tt' rfl)
        (fun r m G' p' hg =>
          LeR.of_leS (fun _ _ h => EndMode.stop_mono sem hSpm m h)
            (hR _ _ _ _ _ _ (EndMode.stop_mono sem hSpm m) (hNR r m G' p' hg)).1
            (hR _ _ _ _ _ _ (EndMode.stop_mono sem hSpm m) (hNR r m G' p' hg)).2)
    have hG₂ : D ∪ N ∪ (B ∪ B') ⊆ D₁ ∪ B' := by
      intro a ha
      have := @hsub a
      simp only [Finset.mem_union] at ha this ⊢
      tauto
    have hgood : Pool.GoodRev M sem D₁ σ₁ (E.part q₁) := by
      obtain ⟨_, hr', rfl⟩ := (segSys_le (M := M) (sem := sem) E t).reach rfl hr
      exact GoodRev.reach hr' (good_one_of_safeDRev hs hD hSp hfit)
    have hP := LeSRev.replace_stuck_via_sound hW hM hE hI hsem hle hleR.stuck hG₂ ht₁
      (hK₁.mono Finset.subset_union_left) (hgood.mono Finset.subset_union_left) hSp₁
    have h1 : StuckLe M sem E D (D₁, σ₁, q₁) (D₁ ∪ B', σ₁, q₁) := by
      have := StuckLe.proof_catch (M := M) (sem := sem) (u := (D₁, σ₁, q₁)) hW hE hsem hK.env
        (Dp := D₁ ∪ B') (π := 1) hDD₁ hK₁ (fun _ _ => rfl)
      simpa only [one_smul] using this
    have hK₂' : Pool.Known E (D₁ ∪ B')
        (σ₁.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2)) q₁ :=
      hK₂.mono (by
        intro a ha
        have := @hsub a
        simp only [Finset.mem_union] at ha this ⊢
        tauto)
    have h3 := StuckLe.proof_catch (M := M) (sem := sem)
      (u := (D₁ ∪ B', σ₁.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2),
        q₁)) hW hE hsem hK.env (Dp := Dp) (hDD₁.trans Finset.subset_union_left) hK₂' hπ
    exact ((h1.proof_trans (proof_stuckLe_of hW hE hsem (hK₁.mono Finset.subset_union_left) hP)).proof_trans
      h3).proof_trans hfin

open Pool in
theorem TEqFRev.proof_showsStuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p →
      LeSRev M sem Sp D c c' p ∧ ShowsStuckS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) :
    ShowsStuckS M sem Sp D₀ c c' p := by
  intro E _ D q t T o hD hS hSp hfit q' hst
  obtain ⟨D₂, σ₂, hr, hne, hd⟩ := hst
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c p :=
    hF.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c' p :=
    hF.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hK' : Pool.Known E D (Cfg.one T t c' p o) q :=
    hS.known (hs'.supports.mono (Finset.coe_subset.2 hD))
  have hG : Sound M sem E (D, Cfg.one T t c p o, q) :=
    GoodRev.sound (u := (D, Cfg.one T t c p o, q)) (good_one_of_safeDRev hs hD hSp hfit)
  obtain ⟨u₁, hseg, he, hr'⟩ := reach_end_of_dead (t := t) hnb hG rfl hr hd
  exact (hF.proof_at_end_stuck hW hM hE hI hsem hR hSpm hD hS hSp hfit hseg he).proof_stuckAt hW hE hsem hK'
    hr' hne hd

theorem TEqRev.proof_stuck_trunc (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (k : ℕ) (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D c c' p) :
    Pool.ShowsStuckS M sem Sp D (Tree.trunc k c) (Tree.trunc k c') p := by
  induction k generalizing Q Sp D c c' p with
  | zero => exact Pool.ShowsStuckS.refl Sp D _ p
  | succ k ih =>
    refine (h.truncF hE hI hW hQ hSp k).proof_showsStuck hW hM hE hI hsem hnb ?_ hSp
    rintro Q' Sp' D' a b p' hSp' ⟨hQ', c₁, c₁', h₁, rfl, rfl⟩
    exact ⟨h₁.le_trunc hW hM hE hI hsem k hQ' hSp', ih hQ' hSp' h₁⟩

open Pool in
theorem TEqRev.proof_showsStuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p) :
    ShowsStuckS M sem Sp D₀ c c' p := by
  intro E _ D q t T o hD hS hSp' hfit q' hst
  obtain ⟨D₂, σ₂, hr, hne, hd⟩ := hst
  obtain ⟨n, hn⟩ := reach_trunc hr
  obtain ⟨τ₂, hr₂, hR₂⟩ := hn 1 (Cfg.one T t (Tree.trunc (1 + n) c) p o)
    (prel_one_of T t ⟨1 + n, le_rfl, rfl⟩ p o)
  -- the pool of `c` cut is dead there: the roots are those of the pool of `c`
  have hd₂ : (sys M sem E).Dead (D₂, τ₂, q') := by
    refine dead_rel (hR₂.flip.mono (fun _ _ _ => trivial) fun _ _ e => e.symm) ?_ hd
    intro s a b p₁ ha hb
    obtain ⟨a', e, hcut⟩ := hR₂.thr hb
    obtain rfl : a' = a := (Prod.mk.inj (Option.some.inj (e.symm.trans ha))).1
    have hne' : b ≠ ⊥ := by
      rintro rfl
      exact hd.1 ⟨s, p₁, hb⟩
    exact (head_cutAbove hcut hne').proof_triv_flip
  have hne₂ : τ₂.pool.dom ≠ ∅ := by
    rw [hR₂.pool.dom_eq]
    exact hne
  have hfit' : Fits sem (Cfg.one T t (Tree.trunc (1 + n) c) p o) (E.part q) := by
    obtain ⟨z, hz⟩ := hfit
    exact ⟨z, fitsAt_one_iff.1 hz⟩
  obtain ⟨D₃, τ₃, hr₃, hne₃, hd₃⟩ :=
    h.proof_stuck_trunc hW hM hE hI hsem hnb (1 + n) hQ hSp E D q t T o hD hS hSp' hfit' q'
      ⟨D₂, τ₂, hr₂, hne₂, hd₂⟩
  have hcut : PRel IsCut Eq (Cfg.one T t (Tree.trunc (1 + n) c') p o) (Cfg.one T t c' p o) :=
    prel_one_of T t ⟨1 + n, rfl⟩ p o
  obtain ⟨σ₃, hr', hR₃⟩ := reach_of_trunc hr₃ hcut
  refine ⟨D₃, σ₃, hr', ?_, ?_⟩
  · have e : σ₃.pool.dom = τ₃.pool.dom := hR₃.pool.dom_eq
    rw [e]
    exact hne₃
  · refine dead_rel (hR₃.flip.mono (fun _ _ _ => trivial) fun _ _ e => e.symm) ?_ hd₃
    intro s a b p₁ ha hb
    obtain ⟨a', e, hc⟩ := hR₃.thr hb
    obtain rfl : a' = a := (Prod.mk.inj (Option.some.inj (e.symm.trans ha))).1
    have hne' : b ≠ ⊥ := by
      rintro rfl
      exact hd₃.1 ⟨s, p₁, hb⟩
    exact (head_isCut hc hne').proof_triv_flip

end Machine

end SSA
