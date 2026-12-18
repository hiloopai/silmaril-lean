module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrStopA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStopB.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt markHeld stripTok)
open _root_.SSA.V96c4f21a.SC.Pool (ftf_fwdAt_own fwdThr_out_skel)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut ftf_backTbl_update_at)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftsOutGoneOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtsOutGoneOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' ρ ρ' ga ga' o z acc Dl σl s κ p Q hat hfit hb hacc hMv hF ho hkp ho'
    ht htok hpQ hpriv hC
  obtain ⟨hN, hT, hσ⟩ := hC
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨hpool, -, hI, hfix, hμs, -, -, htx, htokx⟩ := fts_ctx hat ht htok
  set bd := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  set t := θ s with htdef
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  have hμp : bd • μ • p = θ • p := by rw [smul_smul, hbdμ]
  have hmem : t ∈ x.pool.pool.dom := FMap.mem_dom_of_eq_some htx
  obtain ⟨hxth, hTt⟩ := fts_tbl_out hat hI hfix hmem hpriv
  rw [hσ] at hTt
  have hσth : σr.th.val s = none := by
    cases h : σr.th.val s with
    | none => rfl
    | some e => rw [h] at hTt; exact absurd hTt (by simp)
  rcases fts_real hat.prodR hbs hbj hMv ht htok with ⟨h1, -, -⟩ | ⟨-, rfl, r'', hr'', rfl⟩
  · rw [hσth] at h1; exact absurd h1 (by simp)
  -- the real move, and the names after
  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr', (ρ, ga, o)) acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr', (((ρ.dropThr s).setRest r'').dropTok s, ga', o)) :=
    EMove.mk hfit (Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩) hMv hF (Finset.disjoint_empty_left _)
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, -⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.stop s p) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty, Finset.union_empty] at hρ's
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  -- the lazy step
  obtain ⟨r', hr', hprod⟩ := Cfg.prod_stopRest hprodx htx htokx
  have hbsl : BStep M sem x.pool t ∅ ∅ (.node (.stop t (μ • p)))
      (((x.pool.dropThr t).setRest r').dropTok t) :=
    BStep.stopRest htx htokx (hsem μ Q p hpQ) hr'
  set xp : Cfg 𝔸 S W Fml Y := ((x.pool.dropThr t).setRest r').dropTok t with hxp
  set xg : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1, x.prod.2.2.1, x.prod.2.2.2.erase t) with hxg
  set lbl : MvLbl 𝔸 W Fml Z := .node (.stop t (μ • p)) with hlbl
  have hsh' : (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) =
      ((LzSt.shown x).1, (LzSt.shown x).2.1, (LzSt.shown x).2.2.1, (LzSt.shown x).2.2.2.erase t) :=
    fts_shown_erase rfl rfl rfl hpriv
  have hshT : (LzSt.shown x).2.2.2.val t = some ⟨μ • Q⟩ := by
    show (stripTok x.priv x.prod).2.2.2.val t = _
    rw [stripTok_run_of hpriv]
    exact Cfg.tok_whole hprodx htokx
  have hJs : Join (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) (runTok W t (μ • Q)) (LzSt.shown x) := by
    rw [hsh']; exact join_runTok_erase hshT
  have hMl : Move sem σl (LzSt.shown x) lbl (σl.withTbl σl.toTbl) (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) :=
    Move.node (EAct.gone t (μ • Q) (μ • p) hJs hσ (hsem μ Q p hpQ)) (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl σl.toTbl) (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) :=
    fits_gone_tgt hFl hσ hJs
  have hpS : supp (𝔸 := 𝔸) (μ • p) ⊆ x.seen := (Cfg.supports_thr hI.seenPool htx).2.2
  have htS : t ∈ x.seen := Cfg.ids_subset hI.seenPool (Finset.mem_union_left _ hmem)
  have hpre : ∀ b ∈ pre, b.2 ∉ ∅ ∪ lbl.names := by
    intro b hb h
    rw [Finset.empty_union] at h
    have h' : b.2 ∈ ({t} ∪ supp (𝔸 := 𝔸) (μ • p) : Finset 𝔸) := h
    rcases Finset.mem_union.1 h' with h' | h'
    · exact hat.proph.seen _ hb (by rw [Finset.mem_singleton.1 h']; exact htS)
    · exact hat.proph.seen _ hb (hpS h')
  have hrest : BackPool bd (σl.withTbl σl.toTbl) (LzSt.ftbOut x xp xg ∅ lbl)
      (θ • ((ρ.dropThr s).setRest r'').dropTok s) := by
    have hpl : θ • ρ.pool = bd • x.pool.pool := hat.rest.pool
    have htl : θ • ρ.tok = bd • x.pool.tok := hat.rest.tok
    refine ⟨?_, ?_, hat.rest.out, ?_⟩
    · show θ • ρ.pool.erase s = bd • x.pool.pool.erase t
      rw [FMap.smul_erase, FMap.smul_erase, hfix, hpl]
    · show θ • ρ.tok.erase s = bd • x.pool.tok.erase t
      rw [FMap.smul_erase, FMap.smul_erase, hfix, htl]
    · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
      obtain ⟨r₀', h1, h2⟩ := join_assoc' hr' hr₀
      refine ⟨r₀', ph, h2, hph, ?_⟩
      have h3 := NomSepAlg.join_smul bd h1
      rw [hμp] at h3
      have h4 : Join (θ • p) (θ • ρ.rest) (θ • r'') := NomSepAlg.join_smul θ hr''
      obtain ⟨w, hw1, hw2⟩ := join_assoc' h4 hrr
      obtain rfl := join_func hw1 h3
      exact hw2
  have htbl : BackTbl bd ∅ (σl.withTbl σl.toTbl) (LzSt.ftbOut x xp xg ∅ lbl)
      ((θ • ((ρ.dropThr s).setRest r'').dropTok s).withTbl (θ • σr').toTbl) :=
    ⟨hat.tbl.lk, hat.tbl.th⟩
  have hnames : ∃ s₁ : Finset 𝔸, s₁ ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s₁ : Set 𝔸) σr' ∧
      Supports (↑s₁ : Set 𝔸)
        ((((ρ.dropThr s).setRest r'').dropTok s, ga', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₁, θ a ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 :=
    ⟨s₀, hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left), hs₀σ,
      fun π hπ => Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ)),
      fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))⟩
  have hhid : Disjoint lbl.names x.env.free := hN.mono_right Finset.subset_union_right
  have hw : Disjoint lbl.names x.wait := hN.mono_right Finset.subset_union_left
  exact fwdThr_out_skel H hat (fun _ _ => rfl) hpool hmvR hacc hFl (LRel.node _) hbsl rfl
    (fun _ _ h => by injection h with h; cases h)
    (fun a p' h => by
      injection h with h
      injection h with h1 h2
      subst h2
      exact stripTok_eq_of_disjoint hT)
    hprod hhid hw (Finset.empty_subset _) hMl hFl' (Finset.disjoint_empty_left _) hnames hat.round
    hpre hrest htbl hat.restTbl ho hat.dirty hat.dirtyTh hbj
    (hat.tkFree.mono_left (fts_tkn_erase x.prod t)) hkp ho' hF

theorem proof_fts_markHeld_join {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : ∀ ℓ ∈ H, e.2.2.1.val ℓ = none) : Join (markHeld H a) e (markHeld H b) := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  refine part_join_iff.2 ⟨j1, j2, FMap.join_iff.2 fun ℓ => ?_, j4⟩
  have hj := FMap.join_iff.1 j3 ℓ
  show OJoin (if ℓ ∈ H then (a.2.2.1.val ℓ).map (fun c => c.setHeld true) else a.2.2.1.val ℓ)
    (e.2.2.1.val ℓ)
    (if ℓ ∈ H then (b.2.2.1.val ℓ).map (fun c => c.setHeld true) else b.2.2.1.val ℓ)
  by_cases hℓ : ℓ ∈ H
  · rw [ite_eq_left hℓ, ite_eq_left hℓ, he ℓ hℓ]
    rw [he ℓ hℓ, OJoin.none_right_iff] at hj
    rw [hj]
    exact OJoin.none_right _
  · rw [ite_eq_right hℓ, ite_eq_right hℓ]
    exact hj

end

theorem proof_fts_strip_runTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {P : Finset 𝔸} {t : 𝔸} (ht : t ∉ P) (Q : Fml) :
    stripTok P (runTok W t Q) = runTok W t Q := by
  refine stripTok_eq_of_disjoint (Finset.disjoint_left.2 fun b hb hbP => ?_)
  have hb' : b = t := by
    simp only [tkn, runTok, Finset.mem_union] at hb
    rcases hb with (hb | hb) | hb
    · exact absurd hb (by simp)
    · exact absurd hb (by simp)
    · simpa using hb
  exact ht (hb' ▸ hbP)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftsOutStopOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtsOutStopOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' ρ ρ' ga ga' o z acc Dl σl s κ p Q hat hfit hb hacc hMv hF ho hkp ho'
    ht htok hpQ hpriv hC
  obtain ⟨hN, hT, hCl, hσ⟩ := hC
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨hpool, -, hI, hfix, hμs, -, -, htx, htokx⟩ := fts_ctx hat ht htok
  set bd := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  set t := θ s with htdef
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  have hμp : bd • μ • p = θ • p := by rw [smul_smul, hbdμ]
  have hmem : t ∈ x.pool.pool.dom := FMap.mem_dom_of_eq_some htx
  obtain ⟨hxth, hTt⟩ := fts_tbl_out hat hI hfix hmem hpriv
  -- the names after (before the real move is read)
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.stop s p) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty, Finset.union_empty] at hρ's hl₀s
  have hln : (MvLbl.node (Lbl.stop s p) : MvLbl 𝔸 W Fml Y).names ⊆ s₀ := MvLbl.supports_iff.1 hl₀s
  have hσ's : Supports (↑s₀ : Set 𝔸) σr' := hMv.supports hs₀σ hln
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, ga, o)) acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', ga', o)) :=
    EMove.mk hfit (Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩) hMv hF (Finset.disjoint_empty_left _)
  have hnames : ∃ s₁ : Finset 𝔸, s₁ ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s₁ : Set 𝔸) σr' ∧
      Supports (↑s₁ : Set 𝔸) ((ρ', ga', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₁, θ a ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 :=
    ⟨s₀, hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left), hσ's,
      fun π hπ => Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ)),
      fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))⟩
  -- the real move
  obtain ⟨e₀, he₀⟩ := Option.ne_none_iff_exists'.1 hσ
  rcases fts_real hat.prodR hbs hbj hMv ht htok with ⟨h1, rfl, rfl⟩ | ⟨h1, -, -⟩
  swap
  · rw [h1] at hTt; rw [he₀] at hTt; exact absurd hTt (by simp)
  have hσrun : σl.th.val t = some (θ • Q, .running) := by rw [← hTt, h1]; rfl
  -- the formula of the run token
  have hshT : (LzSt.shown x).2.2.2.val t = some ⟨μ • Q⟩ := by
    show (stripTok x.priv x.prod).2.2.2.val t = _
    rw [stripTok_run_of hpriv]
    exact Cfg.tok_whole hprodx htokx
  obtain ⟨R, -, hgR⟩ := Cfg.take_env hFl.prod
  have hQe : μ • Q = θ • Q := by
    have h1' := run_mono (Sub.of_join_left hgR) hshT
    rw [hFl.agree.runs t (θ • Q) hσrun] at h1'
    injection h1' with h1'
    injection h1' with h1'
    exact h1'.symm
  -- the part is fixed by the bindings
  have hpS : supp (𝔸 := 𝔸) (μ • p) ⊆ x.seen := (Cfg.supports_thr hI.seenPool htx).2.2
  have htS : t ∈ x.seen := Cfg.ids_subset hI.seenPool (Finset.mem_union_left _ hmem)
  have hpw : Disjoint (supp (𝔸 := 𝔸) (μ • p)) x.wait := by
    refine (hN.mono_left fun b hb => ?_).mono_right Finset.subset_union_left
    show b ∈ ({t} ∪ supp (𝔸 := 𝔸) (μ • p) : Finset 𝔸)
    exact Finset.mem_union_right _ hb
  have hpe : θ • p = μ • p := by
    rw [← hμp]
    exact hat.proph.fix_smul (supp_supports _) hpS hpw
  -- the lazy step
  obtain ⟨E', hE1, hE2, hprod⟩ := Cfg.prod_stop_out hprodx htx htokx
  have hbsl : BStep M sem x.pool t ∅ ∅ (.node (.stop t (μ • p))) ((x.pool.dropThr t).dropTok t) :=
    BStep.stop htx htokx (hsem μ Q p hpQ)
  set xp : Cfg 𝔸 S W Fml Y := (x.pool.dropThr t).dropTok t with hxp
  set xg : Part 𝔸 W Fml := (E'.1, E'.2.1, E'.2.2.1, E'.2.2.2.erase t) with hxg
  set lbl : MvLbl 𝔸 W Fml Z := .node (.stop t (μ • p)) with hlbl
  set Hm : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun ℓ =>
    (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false with hHm
  have hsh : (LzSt.shown x) = markHeld Hm (stripTok x.priv x.prod) := rfl
  have hsh' : (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) = markHeld Hm (stripTok x.priv xg) := rfl
  have hcl : ∀ ℓ ∈ Hm, (μ • p).2.2.1.val ℓ = none := by
    intro ℓ hℓ
    rw [hHm, Finset.mem_filter, Finset.mem_sdiff] at hℓ
    obtain ⟨⟨-, hℓp⟩, hℓf⟩ := hℓ
    cases hv : (μ • p).2.2.1.val ℓ with
    | none => rfl
    | some c =>
      rcases hCl ℓ (FMap.mem_dom_of_eq_some hv) with h | h
      · exact absurd h hℓp
      · exfalso
        cases hl : x.pool.lk.val ℓ with
        | none => rw [hl] at hℓf; exact absurd hℓf (by simp)
        | some e =>
          obtain ⟨R', e'⟩ := e
          cases e' with
          | free r => exact h R' r hl
          | held => rw [hl] at hℓf; exact absurd hℓf (by simp [LockE.isHeld])
  have hj1 : Join (μ • p) (markHeld Hm (stripTok x.priv E')) (LzSt.shown x) := by
    have := stripTok_join (P := x.priv) hE1
    rw [stripTok_eq_of_disjoint hT] at this
    rw [hsh]
    exact join_comm (proof_fts_markHeld_join (join_comm this) hcl)
  have hj2 : Join (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) (runTok W t (μ • Q))
      (markHeld Hm (stripTok x.priv E')) := by
    have := stripTok_join (P := x.priv) hE2
    rw [proof_fts_strip_runTok hpriv] at this
    rw [hsh']
    exact proof_fts_markHeld_join this fun _ _ => rfl
  obtain ⟨g₁, hg₁a, hg₁b⟩ := join_assoc' hj1 hj2
  rw [hQe] at hg₁b
  have hpQ' : μ • p ∈ sem (θ • Q) := by rw [← hQe]; exact hsem μ Q p hpQ
  have hMl : Move sem σl (LzSt.shown x) lbl
      (σl.withTbl (σl.toTbl.thIns t (θ • Q, .stopped (μ • p)))) (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) :=
    Move.node (EAct.stop t (θ • Q) (μ • p) hg₁b hσrun (TAct.stop t (θ • Q) (μ • p) hσrun hpQ' hg₁a))
      (Finset.disjoint_empty_left _)
  have hFl' : Fits sem (σl.withTbl (σl.toTbl.thIns t (θ • Q, .stopped (μ • p))))
      (LzSt.shown (LzSt.ftbOut x xp xg ∅ lbl)) :=
    fits_stop_tgt hFl hσrun hpQ' hg₁b hg₁a
  have hpre : ∀ b ∈ pre, b.2 ∉ ∅ ∪ lbl.names := by
    intro b hb h
    rw [Finset.empty_union] at h
    have h' : b.2 ∈ ({t} ∪ supp (𝔸 := 𝔸) (μ • p) : Finset 𝔸) := h
    rcases Finset.mem_union.1 h' with h' | h'
    · exact hat.proph.seen _ hb (by rw [Finset.mem_singleton.1 h']; exact htS)
    · exact hat.proph.seen _ hb (hpS h')
  have htσ : t ∈ σl.th.dom := FMap.mem_dom_of_eq_some hσrun
  have hdom : (σl.withTbl (σl.toTbl.thIns t (θ • Q, .stopped (μ • p)))).th.dom = σl.th.dom := by
    show (σl.th.insert t _).dom = _
    rw [FMap.dom_insert, Finset.insert_eq_of_mem htσ]
  have hrest : BackPool bd (σl.withTbl (σl.toTbl.thIns t (θ • Q, .stopped (μ • p))))
      (LzSt.ftbOut x xp xg ∅ lbl) (θ • (ρ.dropThr s).dropTok s) := by
    have hpl : θ • ρ.pool = bd • x.pool.pool := hat.rest.pool
    have htl : θ • ρ.tok = bd • x.pool.tok := hat.rest.tok
    refine ⟨?_, ?_, hat.rest.out, ?_⟩
    · show θ • ρ.pool.erase s = bd • x.pool.pool.erase t
      rw [FMap.smul_erase, FMap.smul_erase, hfix, hpl]
    · show θ • ρ.tok.erase s = bd • x.pool.tok.erase t
      rw [FMap.smul_erase, FMap.smul_erase, hfix, htl]
    · obtain ⟨r₀, ph, h1, h2, h3⟩ := hat.rest.rest
      refine ⟨r₀, ph, h1, ?_, h3⟩
      rw [hdom]
      exact h2
  have htbl : BackTbl bd ∅ (σl.withTbl (σl.toTbl.thIns t (θ • Q, .stopped (μ • p))))
      (LzSt.ftbOut x xp xg ∅ lbl) ((θ • (ρ.dropThr s).dropTok s).withTbl
        (θ • σr.withTbl (σr.toTbl.thIns s (Q, .stopped p))).toTbl) := by
    refine ⟨fun ℓ => hat.tbl.lk ℓ, fun a => ?_⟩
    have hn : a = t → a ∉ (bd • xp).th.dom := fun ha h => by
      have h' : bd t ∈ (bd • x.pool.th).dom := by rw [hfix, ← ha]; exact h
      rw [FMap.mem_smul_dom] at h'
      exact (FMap.not_mem_dom_iff.2 hxth) h'
    by_cases ha : a = t
    · rw [ite_eq_right (hn ha)]
      have hk : ¬ (a ∈ (∅ : Finset 𝔸) ∨ a ∈ x.park.2.1.dom) := by
        rintro (h | h)
        · exact Finset.notMem_empty _ h
        · exact (hI.deadThr a h).2 (ha ▸ hmem)
      rw [ite_eq_right hk, ha]
      show (θ • σr.th.insert s (Q, ThrE.stopped p)).val (θ s) = (σl.th.insert t _).val t
      rw [FMap.smul_val_apply, FMap.val_insert_self, FMap.val_insert_self]
      show some (θ • Q, ThrE.stopped (θ • p)) = _
      rw [hpe]
    · have hθa : θ⁻¹ a ≠ s := fun h => ha (by rw [htdef, ← h, FinPerm.apply_inv_self])
      have e1 : ((θ • (ρ.dropThr s).dropTok s).withTbl
          (θ • σr.withTbl (σr.toTbl.thIns s (Q, .stopped p))).toTbl).th.val a =
          ((θ • ρ).withTbl (θ • σr).toTbl).th.val a := by
        show (θ • σr.th.insert s _).val a = (θ • σr.th).val a
        rw [FMap.smul_val, FMap.smul_val, FMap.val_insert_of_ne _ hθa]
      rw [e1, hat.tbl.th a, hdom]
      have e2 : (σl.withTbl (σl.toTbl.thIns t (θ • Q, .stopped (μ • p)))).th.val a = σl.th.val a :=
        FMap.val_insert_of_ne _ ha _
      rw [e2]
      rfl
  have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.thIns s (Q, .stopped p)))
      (σl.withTbl (σl.toTbl.thIns t (θ • Q, .stopped (μ • p)))) :=
    ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
  have htk : Disjoint (tkn xg) x.env.free :=
    hat.tkFree.mono_left ((fts_tkn_erase E' t).trans (tkn_mono ⟨_, hE1⟩))
  exact fwdThr_out_skel H hat (fun _ _ => rfl) hpool hmvR hacc hFl (LRel.node _) hbsl rfl
    (fun _ _ h => by injection h with h; cases h)
    (fun a p' h => by
      injection h with h
      injection h with h1 h2
      subst h2
      exact stripTok_eq_of_disjoint hT)
    hprod (hN.mono_right Finset.subset_union_right) (hN.mono_right Finset.subset_union_left)
    (Finset.empty_subset _) hMl hFl' (Finset.disjoint_empty_left _) hnames hround
    hpre hrest htbl hat.restTbl ho hat.dirty hat.dirtyTh hbj htk hkp ho' hF

end

theorem proof_fts_setRest_join {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g z' z k r' : Part 𝔸 W Fml}
    (hz' : BigJoin (σ.part g) σ.slots z') (hr : Join σ.rest k r') (hk : Join z' k z) :
    BigJoin ((σ.setRest r').part g) (σ.setRest r').slots z := by
  obtain ⟨R, hR, hjR⟩ := hz'.take Cfg.rest_mem_slots
  have e : σ.part g .rest = σ.rest := rfl
  rw [e] at hjR
  obtain ⟨y, hy, hyz⟩ := join_xchg hjR hk
  obtain rfl := join_func hy hr
  rw [Cfg.part_setRest, Cfg.slots_setRest]
  exact BigJoin.replace Cfg.rest_mem_slots hR hyz

theorem proof_fts_prod_thIns_running {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    (hP : BigJoin (σ.part g) σ.slots P) (hn : σ.th.val t = none) (Q : Fml) :
    BigJoin ((σ.withTbl (σ.toTbl.thIns t (Q, .running))).part g)
      (σ.withTbl (σ.toTbl.thIns t (Q, .running))).slots P := by
  rw [Cfg.part_thIns, Cfg.slots_thIns]
  refine BigJoin.put (fun h => ?_) hP (join_comm (join_emp _))
  rw [Cfg.ent_mem_slots] at h
  exact FMap.not_mem_dom_iff.2 hn h

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftsDeferOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtsDeferOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' ρ ρ' ga ga' o z acc Dl σl s κ p Q hat hfit hb hacc hMv hF ho hkp ho'
    ht htok hpQ hpriv hN
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨hpool, -, hI, hfix, hμs, -, -, htx, htokx⟩ := fts_ctx hat ht htok
  set bd := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  set t := θ s with htdef
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ ∅ (.node (.stop s p)) acc (ρ', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p' : Part 𝔸 W Fml),
      x.pool.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ', p') := fun k v κ' p' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  have hdl : Disjoint (∅ : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) := Finset.disjoint_empty_left _
  have hμp : bd • μ • p = θ • p := by rw [smul_smul, hbdμ]
  have hμQ : bd • μ • Q = θ • Q := by rw [smul_smul, hbdμ]
  have hmem : t ∈ x.pool.pool.dom := FMap.mem_dom_of_eq_some htx
  obtain ⟨hxth, hTt⟩ := fts_tbl_out hat hI hfix hmem hpriv
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.stop s p) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty, Finset.union_empty] at hρ's hl₀s
  have hln : (MvLbl.node (Lbl.stop s p) : MvLbl 𝔸 W Fml Y).names ⊆ s₀ := MvLbl.supports_iff.1 hl₀s
  have hσ's : Supports (↑s₀ : Set 𝔸) σr' := hMv.supports hs₀σ hln
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸) ((ρ', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ b ∈ s₀, θ b ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))
  have hpl : θ • ρ.pool = bd • x.pool.pool := hat.rest.pool
  have htl : θ • ρ.tok = bd • x.pool.tok := hat.rest.tok
  -- the lazy step: a running entry, then the thread stops in the own table
  set T₁ : Tbl 𝔸 W Fml := x.pool.toTbl.thIns t (μ • Q, .running) with hT₁
  have hkind : OwnKind x.pool x.priv t T₁ (runTok W t (μ • Q)) :=
    OwnKind.deferStop hxth hpriv htx htokx
  have hth1 : (x.pool.withTbl T₁).th.val t = some (μ • Q, .running) := FMap.val_insert_self _ _ _
  have hstl : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) t ∅ ∅
      ((((x.pool.withTbl T₁).withTbl
        ((x.pool.withTbl T₁).toTbl.thIns t (μ • Q, .stopped (μ • p)))).dropThr t).dropTok t) :=
    Step.stop (σ := x.pool.withTbl T₁) htx htokx hth1 (hsem μ Q p hpQ)
  set σ₂' : Cfg 𝔸 S W Fml Y := (((x.pool.withTbl T₁).withTbl
      ((x.pool.withTbl T₁).toTbl.thIns t (μ • Q, .stopped (μ • p)))).dropThr t).dropTok t with hσ₂'
  have hT1prod : BigJoin ((x.pool.withTbl T₁).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (x.pool.withTbl T₁).slots x.prod := proof_fts_prod_thIns_running hprodx hxth _
  have hprod1 : BigJoin (σ₂'.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) σ₂'.slots
      ((x.prod.1, x.prod.2.1, x.prod.2.2.1, x.prod.2.2.2.erase t) : Part 𝔸 W Fml) :=
    Cfg.prod_stop_own hT1prod htx hth1 htokx
  have hJe : Join ((x.prod.1, x.prod.2.1, x.prod.2.2.1, x.prod.2.2.2.erase t) : Part 𝔸 W Fml)
      (runTok W t (μ • Q)) x.prod := join_runTok_erase (Cfg.tok_whole hprodx htokx)
  obtain ⟨R, -, hjR⟩ := hprod1.take Cfg.rest_mem_slots
  obtain ⟨r', hr', -⟩ := join_assoc (join_comm hjR) hJe
  have hr'' : Join σ₂'.rest (runTok W t (μ • Q)) r' := hr'
  have hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots x.prod := proof_fts_setRest_join hprod1 hr'' hJe
  obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
  obtain ⟨k', hjk, hr₀k⟩ := join_assoc hr₀ hr'
  set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
    ⟨σ₂'.setRest r', x.prod, x.env, x.wait, x.priv, x.bound, x.seen, k'⟩ with hx'
  have hx'e : x' = ⟨σ₂'.setRest r', x.prod, x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅, k'⟩ := by
    rw [hx', Finset.union_empty, Finset.union_empty]
  have hsh : (LzSt.shown x') = (LzSt.shown x) := rfl
  have hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) x.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp (runTok W t (μ • Q)) ⊆ s₁ := by
    intro s₁ h
    obtain ⟨hts, hQs⟩ := Cfg.supports_tok h htokx
    refine ⟨Tbl.supports_thIns (Cfg.supports_tbl h) hts fun π hπ =>
      Prod.ext (smul_eq_of_fixes_supp fun b hb => hπ b (hQs hb)) rfl, ?_⟩
    rw [supp_runTok]
    exact Finset.insert_subset hts hQs
  have hproph : Proph pre x' :=
    ⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 hjk
  have hk'h : k'.2.1 = x.park.2.1 := join_func j2 (join_emp _)
  have hk'c : k'.2.2.1 = x.park.2.2.1 := join_func j3 (join_emp _)
  have hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p₁ : Part 𝔸 W Fml), x'.pool.lk.val ℓ = some (R, .free p₁) →
      ℓ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p₁.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p₁) (tkn x'.park) := by
    intro ℓ R₁ p₁ hl hnp
    rcases hat.dirty ℓ R₁ p₁ hl hnp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun hd => h (hd.mono_right (tkn_mono ⟨_, join_comm hjk⟩)))
  have hx'th : ∀ b, b ≠ t → x'.pool.th.val b = x.pool.th.val b := fun b hb => by
    show ((x.pool.th.insert t (μ • Q, .running)).insert t (μ • Q, .stopped (μ • p))).val b = _
    rw [FMap.val_insert_of_ne _ hb, FMap.val_insert_of_ne _ hb]
  have hx'tt : x'.pool.th.val t = some (μ • Q, .stopped (μ • p)) := FMap.val_insert_self _ _ _
  have hdirtyTh : ∀ (b : 𝔸) (Q₁ : Fml) (p₁ : Part 𝔸 W Fml),
      x'.pool.th.val b = some (Q₁, .stopped p₁) → b ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.stop b p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) := by
    intro b Q₁ p₁ hb hnp
    by_cases hbt : b = t
    · rw [hbt, hx'tt] at hb
      have e : (μ • Q, ThrE.stopped (μ • p)) = (Q₁, ThrE.stopped p₁) := Option.some.inj hb
      have e2 : ThrE.stopped (μ • p) = ThrE.stopped p₁ := congrArg Prod.snd e
      injection e2 with e2
      rw [hbt, ← e2]
      exact hN
    · rw [hx'th b hbt] at hb
      exact hat.dirtyTh b Q₁ p₁ hb hnp
  have htk : Disjoint (tkn x.prod) x.env.free := hat.tkFree
  have hρx : (bd • x'.pool.th).val t = some (θ • Q, .stopped (θ • p)) := by
    have := FMap.smul_val_of_some bd hx'tt
    rw [hfix] at this
    rw [this]
    show some (bd • μ • Q, ThrE.stopped (bd • μ • p)) = _
    rw [hμQ, hμp]
  have htd' : t ∈ (bd • x'.pool).th.dom := by
    show t ∈ (bd • x'.pool.th).dom
    rw [FMap.hdom, hρx]; simp
  have hfilt : ∀ (P : 𝔸 → Prop) [DecidablePred P], ¬ P t →
      x'.pool.th.dom.filter P = x.pool.th.dom.filter P := fun P _ hP => by
    show ((x.pool.th.insert t (μ • Q, .running)).insert t (μ • Q, .stopped (μ • p))).dom.filter P = _
    rw [FMap.dom_insert, FMap.dom_insert, Finset.insert_idem, Finset.filter_insert, ite_eq_right hP]
  rcases fts_real hat.prodR hbs hbj hMv ht htok with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, r'', hr''r, rfl⟩
  · -- the real table has the thread running: the entry is stopped there
    have hσrun : σl.th.val t = some (θ • Q, .running) := by rw [← hTt, h1]; rfl
    have htσ : t ∈ σl.th.dom := FMap.mem_dom_of_eq_some hσrun
    have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.thIns s (Q, .stopped p))) σl :=
      ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
    have hrest : BackPool bd σl x' (θ • (ρ.dropThr s).dropTok s) := by
      refine ⟨?_, ?_, hat.rest.out, ⟨r₀, ph, hr₀k, ?_, hrr⟩⟩
      · show θ • ρ.pool.erase s = bd • x.pool.pool.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, hpl]
      · show θ • ρ.tok.erase s = bd • x.pool.tok.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, htl]
      · rw [hfilt _ fun h => h.2 htσ]
        refine hph.congr fun b hb => ?_
        have hbt : b ≠ t := fun e => (Finset.mem_filter.1 hb).2.2 (e ▸ htσ)
        show _ = ((x'.pool.th.val b).map fun e => e.2.part).getD emp
        rw [hx'th b hbt]
    have htbl : BackTbl bd ∅ σl x'
        ((θ • (ρ.dropThr s).dropTok s).withTbl
          (θ • σr.withTbl (σr.toTbl.thIns s (Q, .stopped p))).toTbl) := by
      refine ftf_backTbl_update_at hat.tbl hfix (fun n _ => rfl) (fun n hn => hx'th n hn)
        (fun n _ => Iff.rfl) (fun n _ => by rw [hk'c]) (fun n _ => by rw [hk'h]) (fun n _ => rfl)
        (fun n hn => by
          show (θ • (σr.toTbl.thIns s (Q, .stopped p))).th.val n = (θ • σr.toTbl).th.val n
          rw [Tbl.smul_thIns]
          exact FMap.val_insert_of_ne _ hn _) ?_ ?_
      · have := hat.tbl.lk t
        show _ = match (bd • x.pool).lk.val t with
          | some e => if t ∈ x.priv ∨ e.2.isHeld = false then some e else σl.lk.val t
          | none => if t ∈ (∅ : Finset 𝔸) ∨ t ∈ k'.2.2.1.dom then none else σl.lk.val t
        rw [hk'c]
        exact this
      · show (θ • (σr.toTbl.thIns s (Q, .stopped p))).th.val t = _
        rw [Tbl.smul_thIns]
        show ((θ • σr.toTbl).th.insert t (θ • (Q, ThrE.stopped p))).val t = _
        rw [FMap.val_insert_self, ite_eq_left htd', ite_eq_left (Or.inr htσ)]
        exact hρx.symm
    obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := T₁)
      (k₀ := runTok W t (μ • Q)) (k' := k') (r' := r') (g₁' := x.prod) (s₁ := t) (B' := ∅)
      (N' := ∅) H hat hfit hrm hMv hF (Finset.disjoint_empty_left _) hFl hkind hstl hna
      hr'' hjk hprod hsup hx'e hsh hacc' (Finset.empty_subset _) hdl hpool hkp
      ho' ho rfl s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl hat.restTbl hdirty hdirtyTh hbj htk
    exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b _ _ => rfl, hat''⟩
  · -- the real table has no entry: the part went to the real rest slot; it is the phantom
    have hσn : σl.th.val t = none := by rw [← hTt, h1]; rfl
    have htσ : t ∉ σl.th.dom := FMap.not_mem_dom_iff.2 hσn
    have htdx : t ∉ x.pool.th.dom := FMap.not_mem_dom_iff.2 hxth
    have hrest : BackPool bd σl x' (θ • ((ρ.dropThr s).setRest r'').dropTok s) := by
      refine ⟨?_, ?_, hat.rest.out, ?_⟩
      · show θ • ρ.pool.erase s = bd • x.pool.pool.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, hpl]
      · show θ • ρ.tok.erase s = bd • x.pool.tok.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, htl]
      · have h4 : Join (bd • μ • p) (θ • ρ.rest) (θ • r'') := by
          rw [hμp]; exact NomSepAlg.join_smul θ hr''r
        obtain ⟨X, hX1, hX2⟩ := join_assoc' h4 (join_comm hrr)
        have hX1' : Join (μ • p) ph (bd⁻¹ • X) := by
          have := NomSepAlg.join_smul bd⁻¹ hX1
          rwa [inv_smul_smul, inv_smul_smul] at this
        refine ⟨r₀, bd⁻¹ • X, hr₀k, ?_, ?_⟩
        · have hS : x'.pool.th.dom.filter (fun a => a ∉ x.priv ∧ a ∉ σl.th.dom) =
              insert t (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σl.th.dom) := by
            show ((x.pool.th.insert t (μ • Q, .running)).insert t
              (μ • Q, .stopped (μ • p))).dom.filter _ = _
            rw [FMap.dom_insert, FMap.dom_insert, Finset.insert_idem, Finset.filter_insert,
              ite_eq_left ⟨hpriv, htσ⟩]
          show BigJoin (fun a => ((x'.pool.th.val a).map fun e => e.2.part).getD emp)
            (x'.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σl.th.dom) (bd⁻¹ • X)
          rw [hS]
          refine BigJoin.insert (fun h => htdx (Finset.mem_filter.1 h).1) (hph.congr fun b hb => ?_)
            ?_
          · have hbt : b ≠ t := fun e => htdx (e ▸ (Finset.mem_filter.1 hb).1)
            rw [hx'th b hbt]
          · rw [hx'tt]
            exact hX1'
        · show Join (bd • r₀) (bd • bd⁻¹ • X) (θ • r'')
          rw [smul_inv_smul]
          exact join_comm hX2
    have htbl : BackTbl bd ∅ σl x'
        ((θ • ((ρ.dropThr s).setRest r'').dropTok s).withTbl (θ • σr').toTbl) := by
      refine ftf_backTbl_update_at hat.tbl hfix (fun n _ => rfl) (fun n hn => hx'th n hn)
        (fun n _ => Iff.rfl) (fun n _ => by rw [hk'c]) (fun n _ => by rw [hk'h]) (fun n _ => rfl)
        (fun n _ => rfl) ?_ ?_
      · have := hat.tbl.lk t
        show _ = match (bd • x.pool).lk.val t with
          | some e => if t ∈ x.priv ∨ e.2.isHeld = false then some e else σl.lk.val t
          | none => if t ∈ (∅ : Finset 𝔸) ∨ t ∈ k'.2.2.1.dom then none else σl.lk.val t
        rw [hk'c]
        exact this
      · show (θ • σr'.th).val t = _
        rw [ite_eq_left htd', ite_eq_right (by rintro (h | h); exacts [hpriv h, htσ h])]
        show (θ • σr'.th).val (θ s) = none
        rw [FMap.smul_val_apply, h1]
        rfl
    obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := T₁)
      (k₀ := runTok W t (μ • Q)) (k' := k') (r' := r') (g₁' := x.prod) (s₁ := t) (B' := ∅)
      (N' := ∅) H hat hfit hrm hMv hF (Finset.disjoint_empty_left _) hFl hkind hstl hna
      hr'' hjk hprod hsup hx'e hsh hacc' (Finset.empty_subset _) hdl hpool hkp
      ho' ho rfl s₀ hs'D hσ's hq's hs'θ hat.round hproph hrest htbl hat.restTbl hdirty hdirtyTh hbj
      htk
    exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b _ _ => rfl, hat''⟩

end

end SSA.V13afee2b.SC.Pool
