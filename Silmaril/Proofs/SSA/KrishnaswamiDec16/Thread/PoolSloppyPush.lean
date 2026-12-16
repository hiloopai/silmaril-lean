module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyEnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyPush.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem GInv.proof_more {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {b b' : Option ℕ} {K K' : KMap 𝔸}
    {q : E.Q} (hG : GInv M sem E (D, σ, (b, K, q))) (hD : D ⊆ D')
    (hK : Supports (↑D' : Set 𝔸) K') : GInv M sem E (D', σ, (b', K', q)) :=
  ⟨hG.env.mono hD, ⟨hG.known.env.mono hD, hG.known.pool.mono (Finset.coe_subset.2 hD),
      ghost_supports_iff.2
        ⟨hK, (ghost_supports_iff.1 hG.known.state).2.mono (Finset.coe_subset.2 hD)⟩⟩,
    hG.good.mono hD⟩

theorem GInv.proof_setThr {D I : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {x : E.ghost.Q} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hG : GInv M sem E (D, σ, x))
    (hs : σ.pool.val s = some (c, p)) (hc' : M.SafeDRev sem (fun _ => Set.univ) Sp I c' p)
    (hID : I ⊆ D) (hSp : StopOk sem Sp (σ.tok.val s)) :
    GInv M sem E (D, σ.setThr s c' p, x) := by
  obtain ⟨hsD, -, hp⟩ := Cfg.supports_thr hG.known.pool hs
  exact ⟨hG.env, ⟨hG.known.env, Cfg.supports_setThr hG.known.pool (Finset.mem_coe.2 hsD)
      (hc'.supports.mono (Finset.coe_subset.2 hID)) (supports_iff_supp.2 hp), hG.known.state⟩,
    hG.good.setThr hs hc' hID hSp⟩

theorem SRel.proof_inv {s : 𝔸} {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {q : E.Q}
    {b : Option ℕ} {K₂ : KMap 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u) :
    ∃ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (K : KMap 𝔸), u = (D, σ, (b, K, q)) ∧
      Split σ σ₁ σ₂ ∧ GInv M sem E (D, σ, (b, K, q)) ∧ D ⊆ D₁ ∧
      (∀ t, t ≠ s → K₂.get t ⊆ K.get t) ∧
      ∀ c p, σ₁.pool.val s = some (c, p) →
        M.SafeDRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) (K.get s) c p ∧
          supp p ⊆ K.get s := by
  cases hR with
  | mk hsp hside hG h1 hsub hids hkle hInv => exact ⟨_, _, _, rfl, hsp, hG, hsub, hkle, hInv⟩

theorem proof_push_start (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {K : KMap 𝔸} {q : E.Q} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hFm : E.Marks F D) (hG : GInv M sem E (D, σ, (b, K, q)))
    (hs : σ.pool.val s = some (c, p)) :
    ∃ g₁ : Part 𝔸 W Fml,
      BigJoin ((((σ.dropThr s).dropTok s).withTbl Tbl.nil).part (E.part q))
        (((σ.dropThr s).dropTok s).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one σ.toTbl s c p (σ.tok.val s)) g₁ ∧
      (∀ c', Split (σ.setThr s c' p) (Cfg.one σ.toTbl s c' p (σ.tok.val s))
          (((σ.dropThr s).dropTok s).withTbl Tbl.nil) ∧
        Fits sem (σ.setThr s c' p) (E.part q)) ∧
      Start (E.sloppy M sem F) D σ.toTbl s p (σ.tok.val s)
        ((b, K, ((σ.dropThr s).dropTok s).withTbl Tbl.nil, g₁, q) : (E.sloppy M sem F).Q) ∧
      (((σ.dropThr s).dropTok s).withTbl Tbl.nil).pool.dom ∪
        (((σ.dropThr s).dropTok s).withTbl Tbl.nil).out.dom ⊆ D := by
  have hfit : Fits sem σ (E.part q) := hG.good.fits
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start hs hfit
  obtain ⟨hsD, hc, hp⟩ := Cfg.supports_thr hG.known.pool hs
  obtain ⟨hK, hq⟩ := ghost_supports_iff.1 hG.known.state
  have hσ₂ : Supports (↑D : Set 𝔸) (((σ.dropThr s).dropTok s).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hG.known.pool (Finset.mem_coe.2 hsD)) (Finset.mem_coe.2 hsD))
      Tbl.supports_nil
  have hg₁ : Supports (↑D : Set 𝔸) g₁ :=
    Cfg.supports_prod hσ₂ (supports_iff_supp.2 (hG.env.supp_part subset_rfl hq)) hside
  refine ⟨g₁, hside, hfit₁, hrest, ⟨hG.env.sloppy hW hM hE hI hsem hFm.smul, hsD,
    Cfg.supports_tbl hG.known.pool, hp, fun Q hQ => (Cfg.supports_tok hG.known.pool hQ).2,
    sloppy_supports_iff.2 ⟨hK, supports_pair hσ₂ (supports_pair hg₁ hq)⟩⟩, ?_⟩
  obtain ⟨-, h2, h3, -⟩ := Cfg.supports_iff.1 hσ₂
  exact Finset.union_subset (FMap.dom_subset_of_supports h2) (FMap.dom_subset_of_supports h3)

theorem proof_seg_inf_link (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {T : Tbl 𝔸 W Fml} {s : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {x : (E.sloppy M sem F).Q} (hFm : E.Marks F D)
    (hl : M.TEqRev sem (fun _ => Set.univ) Sp I c c' p) (hID : I ⊆ D)
    (hS : Start (E.sloppy M sem F) D T s p o x)
    (hfit : Fits sem (Cfg.one T s c p o) ((E.sloppy M sem F).part x))
    (hi : (segMark M sem E F s).Inf (D, Cfg.one T s c p o, x)) :
    (segMark M sem E F s).Inf (D, Cfg.one T s c' p o, x) := by
  rcases seg_marks_cases hFm hi with hinf | ⟨w, hr, hFw, hd⟩
  · exact Sys.Inf.mark
      (Machine.TEqFRev.pool_inf_seg hW hE hI hsem (Machine.TEqRev.unfold hl) hID hS hfit hinf)
  · obtain ⟨Dw, σw, xw⟩ := w
    obtain ⟨π, Dp, σ₁', hπ, hr', hd'⟩ :=
      Machine.TEqFRev.pool_div_seg hW hE hI hsem (Machine.TEqRev.unfold hl) hID hS hfit hr hd
    refine Sys.Inf.of_reach (Sys.mark_reach_iff.2 hr')
      (Sys.Div.mark_inf (fun v v' hv hst => seg_keeps_marks hFm hv (Or.inl hst)) ?_ hd')
    exact hFm.smul π hπ _ hFw

theorem proof_push_junction (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : 𝔸} {D' U Ls G : Finset 𝔸} {σ σ₁ σ₂ σx : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml}
    {b : Option ℕ} {K K₂ K' : KMap 𝔸} {q : E.Q} {c₁ c₁' : Tree (thrSigF 𝔸 Fml S).R X}
    {p₁ : Part 𝔸 W Fml} {π ρ : FinPerm 𝔸}
    (hsp : Split σ σ₁ σ₂) (ht₁ : σ₁.pool.val s = some (c₁, p₁))
    (hKU : Known (E.sloppy M sem F) U (σ₁.hole s p₁.2)
      ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q))
    (hkle : ∀ t, t ≠ s → K.get t ⊆ K₂.get t)
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) (K.get s) c₁ p₁)
    (hspx : Split σx (π • σ₁.setThr s c₁' p₁) (π • σ₂))
    (hcL : Supports (↑Ls : Set 𝔸) (π • c₁')) (hpL : supp (π • p₁) ⊆ Ls)
    (hklex : ∀ t, t ≠ s → (π • K₂).get t ⊆ K'.get t)
    (hπs : π s = s) (hρs : ρ s = s) (hρU : ∀ a ∈ U.map π.toEmbedding, ρ a = a)
    (hρL : ∀ a ∈ Ls, ρ a = a)
    (hnames : (K.get s).map (ρ * π).toEmbedding ⊆ K'.get s)
    (hlink : c₁' = c₁ ∨ (IsThr c₁ ∧ IsThr c₁' ∧
      M.TEqRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) G c₁ c₁' p₁))
    (hsD : s ∈ D') :
    KLe E (D', (ρ * π) • σ, (b, (ρ * π) • K, (ρ * π) • q)) (D', σx, (b, K', π • q)) ∨
      Pend M sem E (D', (ρ * π) • σ, (b, (ρ * π) • K, (ρ * π) • q))
        (D', σx, (b, K', π • q)) := by
  have hρπs : (ρ * π) s = s := by rw [FinPerm.mul_apply, hπs, hρs]
  obtain ⟨hK₂U, hx₂U⟩ := sloppy_supports_iff.1 hKU.state
  have eσ₂ : (ρ * π) • σ₂ = π • σ₂ :=
    mul_smul_of_fixes_map (fun θ hθ => congrArg Prod.fst (hx₂U θ hθ)) hρU
  have eq : (ρ * π) • q = π • q :=
    mul_smul_of_fixes_map (fun θ hθ => congrArg
      (fun y : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => y.2.2) (hx₂U θ hθ)) hρU
  have eK₂ : (ρ * π) • K₂ = π • K₂ := mul_smul_of_fixes_map hK₂U hρU
  have ehole : (ρ * π) • σ₁.hole s p₁.2 = π • σ₁.hole s p₁.2 :=
    mul_smul_of_fixes_map hKU.pool hρU
  have ec' : (ρ * π) • c₁' = π • c₁' := by
    rw [mul_smul]
    exact hcL ρ fun a ha => hρL a (Finset.mem_coe.1 ha)
  have ep : (ρ * π) • p₁ = π • p₁ := by
    rw [mul_smul]
    exact smul_eq_of_fixes_supp fun a ha => hρL a (hpL ha)
  -- the pool of the second run is that of the first, with the tree of `s`
  have key : ∀ θ : FinPerm 𝔸, θ s = s → ∀ (Y : Tree (thrSigF 𝔸 Fml S).R X) (Z : Part 𝔸 W Fml),
      (θ • σ₁.hole s p₁.2).setThr s Y Z = (θ • σ₁).setThr s Y Z := fun θ hθ Y Z => by
    rw [Cfg.hole, Cfg.smul_setThr, hθ, Cfg.setThr_setThr]
  have e₁ : ((ρ * π) • σ₁).setThr s (π • c₁') (π • p₁) = π • σ₁.setThr s c₁' p₁ := by
    rw [Cfg.smul_setThr, hπs, ← key (ρ * π) hρπs, ehole, key π hπs]
  have hval₁ : (π • σ₁.setThr s c₁' p₁).pool.val s = some (π • c₁', π • p₁) := by
    rw [Cfg.smul_setThr, hπs]
    exact FMap.val_insert_self _ _ _
  have hn₁ : ((ρ * π) • σ₂).pool.val s = none := by
    rw [eσ₂]
    exact hspx.pool.right_none hval₁
  have hn₂ : ((ρ * π) • σ₂).tok.val s = none := by
    rw [eσ₂]
    exact hspx.tokR s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hval₁))
  have hσx : σx = ((ρ * π) • σ).setThr s (π • c₁') (π • p₁) := by
    have h1 := (hsp.smul (ρ * π)).setThr_left hn₁ hn₂ (π • c₁') (π • p₁)
    rw [eσ₂, e₁] at h1
    exact hspx.func h1
  have hyval : ((ρ * π) • σ).pool.val s = some ((ρ * π) • c₁, π • p₁) := by
    have h1 := FMap.smul_val_of_some (ρ * π) (hsp.pool.left ht₁)
    rw [hρπs, Prod.smul_mk, ep] at h1
    exact h1
  -- the names of the threads
  have hK' : ∀ t, ((ρ * π) • K).get t ⊆ K'.get t := fun t => by
    obtain ⟨t', rfl⟩ : ∃ t', t = (ρ * π) t' :=
      ⟨(ρ * π)⁻¹ t, (FinPerm.apply_inv_self _ t).symm⟩
    rw [KMap.smul_get]
    by_cases hts : t' = s
    · rw [hts, hρπs]
      exact hnames
    · have hne : (ρ * π) t' ≠ s := fun h => hts ((ρ * π).injective (h.trans hρπs.symm))
      refine (Finset.map_subset_map.2 (hkle t' hts)).trans ?_
      rw [← KMap.smul_get, eK₂]
      exact hklex _ hne
  -- the tree of the first run is safe
  have etok : σ₁.tok.val s = σ.tok.val s := hsp.tok_left (FMap.mem_dom_of_eq_some ht₁)
  have hsafe' : M.SafeDRev sem (fun _ => Set.univ) (((ρ * π) • σ).stopPost sem s) (K'.get s)
      ((ρ * π) • c₁) (π • p₁) := by
    have h0 : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem s) (K.get s) c₁ p₁ := by
      rw [← Cfg.stopPost_congr etok]
      exact hsafe
    have h1 := Machine.SafeDRev.smul hE hsem (ρ * π) (Q := fun _ => Set.univ)
      (Q' := fun _ => Set.univ) (Sp' := ((ρ * π) • σ).stopPost sem ((ρ * π) s))
      (fun _ _ _ => trivial) (stopPost_smul hsem (ρ * π) σ s) h0
    rw [hρπs, ep] at h1
    exact h1.weaken hnames (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  subst hσx
  rw [← eq]
  rcases hlink with hcc | ⟨hT, hT', hlk⟩
  · refine Or.inl ⟨rfl, ?_, rfl, rfl, hK'⟩
    show ((ρ * π) • σ).setThr s (π • c₁') (π • p₁) = (ρ * π) • σ
    rw [← ec', hcc]
    exact Cfg.setThr_self hyval
  · have hlk' : M.TEqRev sem (fun _ => Set.univ) (((ρ * π) • σ).stopPost sem s)
        (G.map (ρ * π).toEmbedding) (π • c₁') ((ρ * π) • c₁) (π • p₁) := by
      have h0 : M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem s) G c₁ c₁' p₁ := by
        rw [← Cfg.stopPost_congr etok]
        exact hlk
      have h1 := Machine.TEqRev.smul hE hsem (ρ * π) (Q := fun _ => Set.univ)
        (Q' := fun _ => Set.univ) (Sp' := ((ρ * π) • σ).stopPost sem ((ρ * π) s))
        (fun _ _ _ => trivial) (stopPost_smul hsem (ρ * π) σ s) h0
      rw [hρπs, ep, ec'] at h1
      exact Machine.TEqRev.symm h1
    exact Or.inr (Pend.mk hsD hyval (hT.smul _) (hT'.smul _)
      (Chain.cons hlk' (hT.smul _) hsafe'.supports (Chain.refl _)) hsafe' hK')

theorem proof_push_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {σ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {b : Option ℕ} {K : KMap 𝔸}
    {q : E.Q} {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    {v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q}
    (hFm : E.Marks F D) (hG : GInv M sem E (D, σ, (b, K, q))) (hKs : K.get s = D)
    (hl : M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem s) I c c' p) (hID : I ⊆ D)
    (hS : Start (E.sloppy M sem F) D σ.toTbl s p (σ.tok.val s)
      ((b, K, σ₂, g₁, q) : (E.sloppy M sem F).Q))
    (hfit₁ : Fits sem (Cfg.one σ.toTbl s c p (σ.tok.val s)) g₁)
    (hR : SRel M sem E F s (D, Cfg.one σ.toTbl s c' p (σ.tok.val s),
      ((b, K, σ₂, g₁, q) : (E.sloppy M sem F).Q)) (D, σ.setThr s c' p, (b, K, q)))
    (hr : (segMark M sem E F s).Reach (D, Cfg.one σ.toTbl s c p (σ.tok.val s),
      ((b, K, σ₂, g₁, q) : (E.sloppy M sem F).Q)) v₁)
    (hC : UCore M sem E F s D u₁ v₁) (hend : v₁.2.1.AtEnd s)
    (hi : (gsys M sem E F).Inf u₁) :
    ∃ (D' : Finset 𝔸) (K' : KMap 𝔸), D ⊆ D' ∧ Supports (↑D' : Set 𝔸) K' ∧
      (gsys M sem E F).Inf (D', σ.setThr s c' p, (b, K', q)) := by
  have hsD : s ∈ D := hS.id
  obtain ⟨hKD, -⟩ := ghost_supports_iff.1 hG.known.state
  cases hC with
  | @mk Dτ U στ σ₁τ σ₂τ g₁τ qτ bτ Kτ K₂τ k hspτ hsideτ hGτ hdomτ hidsτ hkleτ hInvτ hDU hUD hKU
      hKsU =>
  obtain ⟨c₁, p₁, e, ht₁, hce⟩ := hend
  obtain ⟨hsafeτ, hpτ, rfl⟩ := hInvτ c₁ p₁ ht₁
  have hr' := Sys.mark_reach_iff.1 hr
  have htok : σ₁τ.tok.val s = σ.tok.val s :=
    (seg_tok hr' (show s ∈ (Cfg.one σ.toTbl s c p (σ.tok.val s) : Cfg 𝔸 S W Fml X).pool.dom from
      Finset.mem_singleton_self s)).2.trans (tokOne_val_self s _)
  -- the run of the segment of `c'`, and the run of the pool with exchanges
  obtain ⟨c₁', π, Dp, G, hπ, hreach, hlink⟩ := Machine.TEqRev.pool_end_link hW hE hI hsem
    (fun _ _ _ => le_rfl) hl hID hS (stopOk_stopPost σ s) hfit₁ hr' ht₁ hce
  obtain ⟨x₁, hrx, hR₁⟩ := (merge_sloppy hW hM hI s).reach hR (Sys.mark_reach_iff.2 hreach)
  have hR₁' : SRel M sem E F s (Dp, π • σ₁τ.setThr s c₁' p₁,
      ((bτ, π • K₂τ, π • σ₂τ, π • g₁τ, π • qτ) : (E.sloppy M sem F).Q)) x₁ := hR₁
  obtain ⟨Dξ, σξ, Kξ, rfl, hspξ, hGξ, hDξ, hkleξ, hInvξ⟩ := hR₁'.proof_inv
  have hπs : π s = s := hπ s hsD
  have hval₁ : (π • σ₁τ.setThr s c₁' p₁).pool.val s = some (π • c₁', π • p₁) := by
    rw [Cfg.smul_setThr, hπs]
    exact FMap.val_insert_self _ _ _
  obtain ⟨hsafeξ, hpξ⟩ := hInvξ _ _ hval₁
  have hsDξ : s ∈ Dξ := (Cfg.supports_thr hGξ.known.pool (hspξ.pool.left hval₁)).1
  -- the names of `s` in the run of `c` that the run of `c'` has not, renamed apart
  obtain ⟨ρ, hρ, hJ⟩ := exists_fresh_perm
    ((Kτ.get s).map π.toEmbedding \ (D ∪ U.map π.toEmbedding ∪ Kξ.get s))
    (D ∪ U.map π.toEmbedding ∪ Kξ.get s) Dp Finset.sdiff_disjoint
  obtain ⟨J, hJeq⟩ : ∃ J, J =
      ((Kτ.get s).map π.toEmbedding \ (D ∪ U.map π.toEmbedding ∪ Kξ.get s)).map ρ.toEmbedding :=
    ⟨_, rfl⟩
  rw [← hJeq] at hJ
  have hρD : ∀ a ∈ D, ρ a = a := fun a ha =>
    hρ a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  have hρU : ∀ a ∈ U.map π.toEmbedding, ρ a = a := fun a ha =>
    hρ a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have hρL : ∀ a ∈ Kξ.get s, ρ a = a := fun a ha => hρ a (Finset.mem_union_right _ ha)
  -- the run of the pool with exchanges, with these names known as names of `s`
  have hrx' : (gsys M sem E F).Reach (D ∪ J, σ.setThr s c' p, (b, K, q))
      (Dξ ∪ J, σξ, (bτ, Kξ, π • qτ)) := greserve hG.env.known hrx (hJ.mono_right hDξ)
  have hle₀ : KLe E (D ∪ J, σ.setThr s c' p, (b, K, q))
      (D ∪ J, σ.setThr s c' p, (b, K.add s J, q)) :=
    ⟨rfl, rfl, rfl, rfl, fun t => KMap.get_subset_add K t s J⟩
  obtain ⟨x₂, hrx₂, hle⟩ := (kle_sim (M := M) (sem := sem) (E := E) (F := F)).reach hle₀ hrx'
  obtain ⟨D₂, σ₂', b₂, K₂', q₂⟩ := x₂
  have hle' : KLe E (Dξ ∪ J, σξ, (bτ, Kξ, π • qτ)) (D₂, σ₂', (b₂, K₂', q₂)) := hle
  obtain ⟨e1, e2, e3, e4, hK₂'⟩ := hle'
  obtain rfl : D₂ = Dξ ∪ J := e1
  obtain rfl : σξ = σ₂' := e2.symm
  obtain rfl : bτ = b₂ := e3.symm
  obtain rfl : q₂ = π • qτ := e4
  have hDJ : D ∪ J ⊆ K₂'.get s := by
    have h1 : (K.add s J).get s ⊆ K₂'.get s := gsys_get_mono hrx₂ s
    rwa [KMap.get_add_self, hKs] at h1
  have hnames : (Kτ.get s).map (ρ * π).toEmbedding ⊆ K₂'.get s := by
    intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.1 ha
    show ρ (π a₀) ∈ K₂'.get s
    by_cases hfix : π a₀ ∈ D ∪ U.map π.toEmbedding ∪ Kξ.get s
    · rw [hρ _ hfix]
      rcases Finset.mem_union.1 hfix with hfix | hfix
      · rcases Finset.mem_union.1 hfix with hfix | hfix
        · exact hDJ (Finset.mem_union_left _ hfix)
        · have ha₀U : a₀ ∈ U := by rwa [FinPerm.mem_map, FinPerm.inv_apply_self] at hfix
          have ha₀D : a₀ ∈ D := hKsU (Finset.mem_inter.2 ⟨ha₀, ha₀U⟩)
          rw [hπ a₀ ha₀D]
          exact hDJ (Finset.mem_union_left _ ha₀D)
      · exact hK₂' s hfix
    · refine hDJ (Finset.mem_union_right _ ?_)
      rw [hJeq]
      exact Finset.mem_map_of_mem _
        (Finset.mem_sdiff.2 ⟨Finset.mem_map_of_mem _ ha₀, hfix⟩)
  -- the rest of the run of `c`, renamed
  have hπρ : ∀ a ∈ D, (ρ * π) a = a := fun a ha => by
    rw [FinPerm.mul_apply, hπ a ha, hρD a ha]
  have hiy : (gsys M sem E F).Inf (Dξ ∪ J, (ρ * π) • στ, (bτ, (ρ * π) • Kτ, (ρ * π) • qτ)) :=
    gcatch_inf (Dp := Dξ ∪ J) hW hE hsem hG.env hFm (hDU.trans hUD) hGτ hπρ hi
  have hlink' : c₁' = c₁ ∨ (IsThr c₁ ∧ IsThr c₁' ∧
      M.TEqRev sem (fun _ => Set.univ) (σ₁τ.stopPost sem s) G c₁ c₁' p₁) := by
    rw [Cfg.stopPost_congr htok]
    exact hlink
  have hjn := proof_push_junction (F := F) (D' := Dξ ∪ J) (K' := K₂') hE hsem hspτ ht₁ hKU hkleτ
    hsafeτ hspξ hsafeξ.supports hpξ (fun t ht => (hkleξ t ht).trans (hK₂' t)) hπs (hρD s hsD)
    hρU hρL hnames hlink' (Finset.mem_union_left _ hsDξ)
  have hix₂ : (gsys M sem E F).Inf (Dξ ∪ J, σξ, (bτ, K₂', π • qτ)) :=
    absorb_sim.inf (R := fun y x => KLe E y x ∨ Pend M sem E y x) hjn hiy
  exact ⟨D ∪ J, K.add s J, Finset.subset_union_left,
    KMap.supports_add (hKD.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (Finset.mem_union_left _ hsD) Finset.subset_union_right,
    Sys.Inf.of_reach hrx₂ hix₂⟩

theorem proof_push (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {K : KMap 𝔸} {q : E.Q} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hFm : E.Marks F D) (hG : GInv M sem E (D, σ, (b, K, q)))
    (hs : σ.pool.val s = some (c, p))
    (hl : M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem s) I c c' p) (hID : I ⊆ D)
    (hi : (gsys M sem E F).Inf (D, σ, (b, K, q))) :
    ∃ (D' : Finset 𝔸) (K' : KMap 𝔸), D ⊆ D' ∧
      GInv M sem E (D', σ.setThr s c' p, (b, K', q)) ∧
      (gsys M sem E F).Inf (D', σ.setThr s c' p, (b, K', q)) := by
  obtain ⟨hsD, hc, hp⟩ := Cfg.supports_thr hG.known.pool hs
  obtain ⟨hKD, hq⟩ := ghost_supports_iff.1 hG.known.state
  -- the names known are names of `s`
  have hK₁ : Supports (↑D : Set 𝔸) (K.add s D) :=
    KMap.supports_add hKD hsD (Finset.Subset.refl D)
  have hK₁s : (K.add s D).get s = D := by
    rw [KMap.get_add_self]
    exact Finset.union_eq_right.2 (KMap.get_subset hKD s)
  have hG₁ : GInv M sem E (D, σ, (b, K.add s D, q)) := hG.proof_more (Finset.Subset.refl D) hK₁
  have hle₀ : KLe E (D, σ, (b, K, q)) (D, σ, (b, K.add s D, q)) :=
    ⟨rfl, rfl, rfl, rfl, fun t => KMap.get_subset_add K t s D⟩
  have hi₁ : (gsys M sem E F).Inf (D, σ, (b, K.add s D, q)) := kle_sim.inf hle₀ hi
  have hGx : GInv M sem E (D, σ.setThr s c' p, (b, K.add s D, q)) :=
    hG₁.proof_setThr hs (Machine.TEqRev.unfold hl).safe' hID (stopOk_stopPost σ s)
  suffices h : ∃ (D' : Finset 𝔸) (K' : KMap 𝔸), D ⊆ D' ∧ Supports (↑D' : Set 𝔸) K' ∧
      (gsys M sem E F).Inf (D', σ.setThr s c' p, (b, K', q)) by
    obtain ⟨D', K', hD', hK', hinf⟩ := h
    exact ⟨D', K', hD', hGx.proof_more hD' hK', hinf⟩
  -- the thread `s` in front
  obtain ⟨g₁, hside, hfit₁, hrest, hS, hids⟩ := proof_push_start hW hM hE hI hsem hFm hG₁ hs
  generalize ((σ.dropThr s).dropTok s).withTbl Tbl.nil = σ₂ at hside hrest hS hids
  have hone : ∀ c₀ : Tree (thrSigF 𝔸 Fml S).R X,
      (Cfg.one σ.toTbl s c₀ p (σ.tok.val s) : Cfg 𝔸 S W Fml X).pool.val s = some (c₀, p) :=
    fun c₀ => FMap.val_single_self _ _
  have hstop : ∀ c₀ : Tree (thrSigF 𝔸 Fml S).R X,
      (Cfg.one σ.toTbl s c₀ p (σ.tok.val s) : Cfg 𝔸 S W Fml X).stopPost sem s
        = σ.stopPost sem s :=
    fun c₀ => Cfg.stopPost_congr (tokOne_val_self s _)
  have hp2 : supp p.2 ⊆ D :=
    (show supp p.2 ⊆ supp ((p.1, p.2) : Part 𝔸 W Fml) from
      supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_right).trans hp
  have hC : UCore M sem E F s D (D, σ, (b, K.add s D, q))
      (D, Cfg.one σ.toTbl s c p (σ.tok.val s),
        ((b, K.add s D, σ₂, g₁, q) : (E.sloppy M sem F).Q)) := by
    refine UCore.mk (U := D) (k := p.2) ?_ hside hG₁ rfl hids
      (fun t _ => Finset.Subset.refl _) ?_ (Finset.Subset.refl D) (Finset.Subset.refl D) ?_
      Finset.inter_subset_right
    · have h1 := (hrest c).1
      rwa [Cfg.setThr_self hs] at h1
    · intro c₀ p₀ h0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((hone c).symm.trans h0))
      rw [hstop, hK₁s]
      exact ⟨hG.good.safe s c p hs, hp, rfl⟩
    · exact ⟨hS.env, Cfg.supports_setThr (hS.known hc).pool (Finset.mem_coe.2 hsD)
        (fun π _ => Tree.smul_bot π)
        (supports_pair (fun π _ => NomSepAlg.smul_emp π) (supports_iff_supp.2 hp2)), hS.state⟩
  have hR : SRel M sem E F s (D, Cfg.one σ.toTbl s c' p (σ.tok.val s),
      ((b, K.add s D, σ₂, g₁, q) : (E.sloppy M sem F).Q))
      (D, σ.setThr s c' p, (b, K.add s D, q)) := by
    refine SRel.mk (hrest c').1 hside hGx rfl (Finset.Subset.refl D) hids
      (fun t _ => Finset.Subset.refl _) ?_
    intro c₀ p₀ h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((hone c').symm.trans h0))
    rw [hstop, hK₁s]
    exact ⟨(Machine.TEqRev.unfold hl).safe'.weaken hID (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl), hp⟩
  by_cases hend : (Cfg.one σ.toTbl s c p (σ.tok.val s) : Cfg 𝔸 S W Fml X).AtEnd s
  · exact proof_push_end hW hM hE hI hsem hFm hG₁ hK₁s hl hID hS hfit₁ hR (Sys.Reach.refl _) hC hend
      hi₁
  · rcases (split_until hW hM hI s D).inf ⟨hC, hend⟩ hi₁ with
      hinf | ⟨u₁, v₁, hr, ⟨hC₁, hend₁⟩, hi'⟩
    · exact ⟨D, K.add s D, Finset.Subset.refl D, hK₁, (merge_sloppy hW hM hI s).inf hR
        (proof_seg_inf_link hW hE hI hsem hFm hl hID hS hfit₁ hinf)⟩
    · exact proof_push_end hW hM hE hI hsem hFm hG₁ hK₁s hl hID hS hfit₁ hR hr hC₁ hend₁ hi'

end Pool

end SSA
