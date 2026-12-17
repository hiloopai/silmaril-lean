module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvOldB.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V0ec8184a.SC.Pool (fwdAt_start_at lib_part_smul)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feo_lazy_move_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl sn B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {e e' : LibSt 𝔸 S W Fml Y E.Q} {acc : Bool}
    {zl : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hlz : LRel NoRes lz l₀) (hlb : SSA.SC.Pool.LbThr M sem E e B N l₀ e') (hacc : acc = true → F e.env)
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part e) l₀ ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hN : N ⊆ sn ∪ B ∪ lz.names)
    (hfit : FitsAt sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) zl)
    (hmv : Move sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) lz σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hfit' : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (Dl, σ, Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) acc
      (Dl ∪ N ∪ supp (𝔸 := 𝔸) zl.1, σ',
        Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ lz.names))) := by
  refine EMove.mk (l := lz) ?_ ?_ ?_ ?_ hd
  · show FitsAt sem σ (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) zl
    rw [shown_start_eq]; exact hfit
  · show (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move _ B N lz acc _
    refine ⟨Or.inr (Or.inr ⟨l₀, hlz, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, hN,
      fun a p _ => stripTok_empty p⟩
    refine BsEnv.env (Or.inl ⟨hlb, hacc⟩) ?_ hok (bigJoin_cfg0 (X := Y) _)
    intro _ _
    show Disjoint _ ((FMap.empty : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml)).dom ∪
      (FMap.empty : FMap 𝔸 (Y × Part 𝔸 W Fml)).dom)
    simp
  · show Move sem σ (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) lz σ'
      (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ lz.names)))
    rw [shown_start_eq, shown_start_eq]; exact hmv
  · show Fits sem σ' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ lz.names)))
    rw [shown_start_eq]; exact hfit'

theorem proof_feo_start (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool)
    (hat : SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hfit : FitsAt sem σr q.2.1 z) (hl : LRel NoRes lb l₀)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q')
    (hq1 : q'.1 = q.1) (hlb : SSA.SC.Pool.LbThr M sem E q.2.2 B N l₀ q'.2.2)
    (hacc : acc = true → F q.2.2.env)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hgv : Disjoint (θ • lb).given x.env.free)
    (hstart : q.1.pool = FMap.empty) (hfr : q'.2.2.free = q.2.2.free) :
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
  have hW := H.back.w1
  have hsem := H.back.semEq
  have hNE := H.back.named
  have libN : (SSA.SC.Pool.Env.liberal M sem E F).Named G :=
    SSA.SC.Pool.Env.Named.liberal hW H.back.pers H.back.equiv H.back.noInv hsem hNE H.fEq
  have hgoOn : (Env.goOn M sem E F d).move q B N lb acc q' := Or.inr ⟨l₀, hl, hm⟩
  have hK : Known (Env.goOn M sem E F d) (D ∪ N ∪ supp (𝔸 := 𝔸) z.1) σr' q' :=
    Known.move_env z hat.knownR hgoOn hMv
  obtain ⟨hgeq, hneq⟩ := hl.names_noRes
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨ρ', g', o'⟩ := q'
  simp only at hq1 hlb hacc hMv hF hstart hfr hfit hK hgoOn
  obtain ⟨Dl, σ, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  -- the move of the liberal environment beside the rest
  have hm0 := hm
  cases hm0 with
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml Y => σ.out.val s) hq1
    simp only [Cfg.dropTok, Cfg.dropOut, FMap.val_erase_self, hout] at h1
    exact absurd h1 (by simp)
  | env hlibmv _ hok hprod =>
  clear hq1
  -- the phase: before the result of the round is taken
  rcases hat.phase with ⟨-, gx, sn, hx, hgx, hP⟩ | ⟨hne, -⟩
  swap
  · exact absurd hstart hne
  have hρ : ρ = cfg0 S Y := hat.rest_cfg0 hx
  subst hρ
  -- the prophecy is empty at a start state
  have hpre : pre = [] := by
    rcases pre with _ | ⟨b, pre⟩
    · rfl
    · have h := hat.proph.wait b List.mem_cons_self
      rw [hx] at h
      simp [LzSt.start] at h
  subst hpre
  have hgfree := hat.gFree
  have htkf := hat.tkFree
  have hlibf := hat.libFree
  generalize he : x.env = e at hx hgx hP hgv hgfree htkf hlibf
  subst hx
  subst hgx
  -- the names of the real state
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hso : Supports (↑s : Set 𝔸) o :=
    fun π hπ => congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hsq π hπ)
  have hGDl : G ⊆ Dl := hP.seen.2.1.trans hP.seen.1
  have hGD : G ⊆ D := hat.gKnown
  obtain ⟨zl, hzl⟩ := hat.fitL
  rw [shown_start_eq] at hzl
  have hge : g = (SSA.SC.Pool.Env.liberal M sem E F).part o := bigJoin_cfg0_eq (X := Y) hat.prodR
  have hg' : g' = (SSA.SC.Pool.Env.liberal M sem E F).part o' := bigJoin_cfg0_eq (X := Y) hprod
  -- the renaming after
  set V : Finset 𝔸 := Dl ∪ supp (𝔸 := 𝔸) zl.1 ∪ e.free with hV
  have hFi : ((↑V : Set 𝔸)ᶜ).Infinite := (Finset.finite_toSet V).infinite_compl
  set A : Finset 𝔸 := D.filter fun a => θ a ∈ Dl with hA
  obtain ⟨θ', hθ'A, hθ'B⟩ := Sys.exists_perm_into θ A N hFi
  have hBA : ∀ a ∈ B, a ∉ A := fun a ha hA' =>
    Finset.disjoint_left.1 hB ha (Finset.mem_union_left _ (Finset.mem_filter.1 hA').1)
  have hBN : B ⊆ N := hlb.known hW
  have hBV : Disjoint (B.map θ'.toEmbedding) V := by
    rw [Finset.disjoint_left]
    intro b hb hbV
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact hθ'B a (hBN ha) (hBA a ha) hbV
  have hsA : ∀ a ∈ s, a ∈ A := fun a ha => Finset.mem_filter.2 ⟨hsD ha, hsθ a ha⟩
  have hGA : ∀ a ∈ G, a ∈ A := fun a ha =>
    Finset.mem_filter.2 ⟨hGD ha, by rw [hat.fixG a ha]; exact hGDl ha⟩
  have hθ'G : ∀ a ∈ G, θ' a = a := fun a ha => (hθ'A a (hGA a ha)).trans (hat.fixG a ha)
  have hθ's : ∀ a ∈ (↑s : Set 𝔸), θ' a = θ a := fun a ha => hθ'A a (hsA a ha)
  have hθ'σ : θ' • σr = θ • σr := hsσ.smul_eq_of_eqOn hθ's
  have hθ'o : θ' • o = e := (hso.smul_eq_of_eqOn hθ's).trans hat.env.symm
  subst hθ'o
  -- the given names, renamed
  have hgs : lb.given ⊆ s := hMv.given_subset hsσ
  have hgθ : (θ' • l₀).given = (θ • lb).given := by
    rw [MvLbl.given_smul, MvLbl.given_smul, ← hgeq]
    exact feo_map_congr fun a ha => hθ's a (Finset.mem_coe.2 (hgs ha))
  have hpart : ∀ q : (SSA.SC.Pool.Env.liberal M sem E F).Q,
      (SSA.SC.Pool.Env.liberal M sem E F).part (θ' • q) = θ' • (SSA.SC.Pool.Env.liberal M sem E F).part q :=
    fun q => lib_part_smul θ' q
  -- the step renamed, with the least names learnt
  have hlb' := hlb.smul H.back.equiv hsem hNE hθ'G
  have hfr' : (θ' • o').free = (θ' • o).free := by
    show o'.free.map θ'.toEmbedding = o.free.map θ'.toEmbedding
    rw [hfr]
  have hsn : Supports (↑sn : Set 𝔸) (θ' • o).pool :=
    fun π hπ => congrArg LibSt.pool (hP.seen.2.2.1 π hπ)
  obtain ⟨N₁, hN₁, hlb₁⟩ := feo_lbThr_least hW H.back.pers H.back.noInv hlb' hfr' hsn
  set B' : Finset 𝔸 := B.map θ'.toEmbedding with hB'
  -- the move of the pool, renamed
  have htbl : (θ' • σr).toTbl = σ.toTbl := by rw [hθ'σ]; exact hat.tbl_start
  have hR : RoundPool τz (θ' • σr) σ := by rw [hθ'σ]; exact hat.round
  obtain ⟨lz, σ', hlz, hmvl, hR', htbl'⟩ := feo_round_move hsem hR htbl hl hMv
  obtain ⟨-, hnz⟩ := hlz.names_noRes
  have hmvl' : Move sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o)) lz σ'
      ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) := by
    rw [hpart, hpart, ← hge, ← hg']; exact hmvl
  have hok' : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o)) (θ' • l₀) ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) := by
    rw [hpart, hpart]; exact hok.smul hsem θ'
  have hacc' : acc = true → F (θ' • o).env := fun h => H.fEq θ' hθ'G _ (hacc h)
  have hfitσ : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) := by
    obtain ⟨w, hw⟩ := hF.smul hsem θ'
    rw [hg', ← hpart] at hw
    exact ⟨w, fitsAt_round hR' htbl' hw⟩
  have hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1) := hBV.mono_right Finset.subset_union_left
  have hN₁' : N₁ ⊆ sn ∪ B' ∪ lz.names := by rw [hnz]; exact hN₁
  have hmove := proof_feo_lazy_move_start (G := G) (Rs := Rs) hlz hlb₁ hacc' hok' hN₁' hzl hmvl'
    hfitσ hd
  have hmove0 := proof_feo_lazy_move_start (G := G) (Rs := Rs) (e := (LibSt.noFree (θ' • o)))
    (e' := (LibSt.noFree (θ' • o'))) hlz (feo_lbThr_noFree hlb₁ hfr') hacc' hok' hN₁' hzl hmvl' hfitσ hd
  have hP' := PreStart.move hW H.back.noInv H.back.pers hNE hP hmove0 rfl
  -- the names of the real state after
  have hmade := libN.made (s ∪ G) o B N l₀ acc o' Finset.subset_union_right
    (hso.mono (by intro a ha; exact Finset.mem_coe.2 (Finset.mem_union_left _ ha))) hlibmv
  set s₀ : Finset 𝔸 := s ∪ G ∪ B ∪ l₀.given with hs₀
  have ho'S : Supports (↑s₀ : Set 𝔸) o' := hmade.1
  have hl₀S : l₀.names ⊆ s₀ := MvLbl.supports_iff.1 hmade.2
  have hg'S : Supports (↑s₀ : Set 𝔸) g' := fun π hπ => by
    rw [hg']
    exact (libN.part π (fun a ha => hπ a (by simp [s₀, ha])) o').symm.trans
      (congrArg (SSA.SC.Pool.Env.liberal M sem E F).part (ho'S π hπ))
  have hstS : Supports (↑s₀ : Set 𝔸)
      ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (cfg0_smul π) (Prod.ext (hg'S π hπ) (ho'S π hπ))
  have hσ'S : Supports (↑s₀ : Set 𝔸) σr' :=
    hMv.supports (hsσ.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))) (by rw [hneq]; exact hl₀S)
  have hs₀D : s₀ ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    simp only [s₀, Finset.mem_union] at ha ⊢
    rcases ha with ((ha | ha) | ha) | ha
    · exact Or.inl (Or.inl (hsD ha))
    · exact Or.inl (Or.inl (hGD ha))
    · exact Or.inl (Or.inr (hBN ha))
    · exact Or.inl (Or.inl (hsD (hgs (hgeq ▸ ha))))
  have hB'N₁ : B' ⊆ N₁ := hlb₁.known hW
  have hnames : ∃ s₁ : Finset 𝔸, s₁ ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s₁ : Set 𝔸) σr' ∧
      Supports (↑s₁ : Set 𝔸) ((cfg0 S Y, g', o') : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s₁, θ' a ∈ Dl ∪ N₁ ∪ supp (𝔸 := 𝔸) zl.1 := by
    refine ⟨s₀, hs₀D, hσ'S, hstS, ?_⟩
    intro a ha
    simp only [s₀, Finset.mem_union] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hθ's a ha]; exact hsθ a ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hθ'G a ha]; exact hGDl ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hB'N₁ (Finset.mem_map_of_mem _ ha)))
    · have ha' : a ∈ s := hgs (hgeq ▸ ha)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hθ's a ha']; exact hsθ a ha'))
  -- the stand-ins of the liberal environment after
  have hlib : ∃ s₂ : Finset 𝔸, Supports (↑s₂ : Set 𝔸) (θ' • o').pool ∧
      Supports (↑s₂ : Set 𝔸) (θ' • o').env ∧ Disjoint s₂ (θ' • o').free := by
    obtain ⟨s₁, hs₁p, hs₁e, hs₁f⟩ := hlibf
    obtain ⟨hp1, he1⟩ := feo_lbThr_pool hW H.back.pers H.back.noInv hlb₁ hfr' hs₁p
    refine ⟨s₁ ∪ B' ∪ (θ' • l₀).given, hp1, ?_, ?_⟩
    · erw [he1]
      exact hs₁e.mono
        (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left))
    rw [hfr']
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hs₁f, ?_⟩, ?_⟩
    · exact hBV.mono_right Finset.subset_union_right
    · rw [hgθ]; exact hgv
  have hnc : ∀ t (y : Y) p o, θ' • l₀ ≠ MvLbl.cont t y p o := by
    intro t y p o h
    cases hl with
    | quiet => simp only [MvLbl.smul_quiet] at h; cases h
    | node _ => simp only [MvLbl.smul_node] at h; cases h
    | cont _ _ _ h' => exact h'.elim
  have hmd : (θ' • l₀).made = ∅ := hlb₁.made_eq
  have htk : Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o'))) (θ' • o').free := by
    rw [hfr']
    refine Finset.disjoint_of_subset_left (feo_tkn_mvOk hok' hmd hnc) ?_
    refine Finset.disjoint_union_left.2 ⟨htkf, ?_⟩
    rw [hgθ]; exact hgv
  have hθg : θ' • g' = (SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o') := by rw [hg', hpart]
  refine ⟨θ', [], gh, LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part (θ' • o')) (θ' • o')
    (sn ∪ B' ∪ lz.names), _, _, hmove, Relation.ReflTransGen.refl,
    fun a ha hθa => hθ'A a (Finset.mem_filter.2 ⟨ha, hθa⟩), ?_⟩
  exact fwdAt_start_at gh hθ'G hnames (hGD.trans (Finset.subset_union_left.trans
    Finset.subset_union_left)) rfl hR' htbl' rfl hP' hθg hlib htk (by rw [hfr']; exact hgfree)
    (Known.move hat.knownL hmove) hK hfitσ hF

end SSA.Vf0941925.SC.Pool
