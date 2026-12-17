module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackBind.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem LzSt.proof_bind_shown_tok {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {w u : 𝔸}
    (hd : Disjoint (supp (𝔸 := 𝔸) x.shown.2) x.wait) (hw : w ∈ x.wait)
    (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) :
    (x.bind w u).shown.2 = x.shown.2 := by
  obtain ⟨s₀, hs₀, hus₀⟩ := hu
  have hsh : Supports (↑s₀ : Set 𝔸) x.shown := fun π hπ => by
    rw [← LzSt.shown_smul, hs₀ π hπ]
  have hsh2 : Supports (↑s₀ : Set 𝔸) x.shown.2 := fun π hπ => congrArg Prod.snd (hsh π hπ)
  have e : (x.bind w u).shown = FinPerm.swap w u • x.shown := LzSt.shown_smul _ x
  rw [e]
  show FinPerm.swap w u • x.shown.2 = x.shown.2
  refine supp_supports x.shown.2 _ fun a ha => FinPerm.swap_apply_of_ne_of_ne ?_ ?_
  · exact fun h => Finset.disjoint_left.1 hd (Finset.mem_coe.1 ha) (h ▸ hw)
  · exact fun h => hus₀ (h ▸ supp_subset hsh2 (Finset.mem_coe.1 ha))

theorem LzBd.proof_shown_tok {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (hw : Disjoint (supp (𝔸 := 𝔸) x.shown.2) x.wait) (hbd : LzBd x l y₀) :
    y₀.shown.2 = x.shown.2 := by
  have key : y₀.shown.2 = x.shown.2 ∧ y₀.wait ⊆ x.wait := by
    induction hbd with
    | one hw' _ hs _ => exact ⟨LzSt.proof_bind_shown_tok hw hw' hs, (LzSt.bind_wait_ssub hw' hs).1.subset⟩
    | more _ hw' _ hs ih =>
      obtain ⟨e, hsub⟩ := ih
      have hd := hw.mono_right hsub
      rw [← e] at hd
      exact ⟨(LzSt.proof_bind_shown_tok hd hw' hs).trans e, (LzSt.bind_wait_ssub hw' hs).1.subset.trans hsub⟩
  exact key.1

theorem BackInv.proof_bind_one
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {w u : 𝔸}
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env))
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (huD : u ∈ D) :
    BackInv sem own G gh D σ (x.bind w u) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part (x.bind w u).env)
      (E.part (x.bind w u).env.env) := by
  obtain ⟨huw, hus, -⟩ := LzSt.fresh_of_supp hu
  have hwsub : (x.bind w u).wait ⊆ x.wait := (LzSt.bind_wait_ssub hw hu).1.subset
  obtain ⟨s₀, hs₀, hus₀⟩ := hu
  obtain ⟨hs₀pool, hs₀prod, -, -, hs₀priv, -, -, hs₀park⟩ := LzSt.supports_iff.1 hs₀
  have hfix : ∀ a, a ≠ w → a ≠ u → FinPerm.swap w u a = a := fun a h1 h2 =>
    FinPerm.swap_apply_of_ne_of_ne h1 h2
  have hβinv : (FinPerm.swap w u)⁻¹ = FinPerm.swap w u := FinPerm.swap_inv w u
  have hnu : ∀ {a}, a ∈ s₀ → a ≠ u := fun h e => hus₀ (e ▸ h)
  have hnw : ∀ {a}, a ∉ x.wait → a ≠ w := fun h e => h (e ▸ hw)
  have hdw : ∀ {A : Finset 𝔸} {a}, Disjoint A x.wait → a ∈ A → a ≠ w := fun hd ha =>
    hnw (Finset.disjoint_left.1 hd ha)
  -- the support of the pool of the source
  obtain ⟨sσ, hsσ, hdσ⟩ := hInv.conf
  have hσw : ∀ {a}, a ∈ sσ → a ≠ w := fun h e =>
    Finset.disjoint_left.1 hdσ h (Finset.mem_union_left _ (e ▸ hw))
  have hσT := Cfg.supports_tbl hsσ
  have hxT := Cfg.supports_tbl hs₀pool
  -- the names that the swap fixes
  have hlk : ∀ ℓ ∈ x.pool.lk.dom, ℓ ≠ w ∧ ℓ ≠ u := fun ℓ h =>
    ⟨hdw hInv.ownWait (Finset.mem_union_left _ h),
      hnu (FMap.dom_subset_of_supports (Tbl.supports_iff.1 hxT).1 h)⟩
  have hth : ∀ a ∈ x.pool.th.dom, a ≠ w ∧ a ≠ u := fun a h =>
    ⟨hdw hInv.ownWait (Finset.mem_union_right _ h),
      hnu (FMap.dom_subset_of_supports (Tbl.supports_iff.1 hxT).2 h)⟩
  have hpv : ∀ a ∈ x.priv, a ≠ w ∧ a ≠ u := fun a h => ⟨hdw hInv.privWait h, hnu (hs₀priv h)⟩
  have hpkL : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ≠ w ∧ ℓ ≠ u := fun ℓ h => by
    obtain ⟨-, R, hR⟩ := hInv.deadLk ℓ h
    exact ⟨hσw (Tbl.supports_lk hσT hR).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.2.1) (hs₀park π hπ)) h)⟩
  have hpkT : ∀ a ∈ x.park.2.1.dom, a ≠ w ∧ a ≠ u := fun a h => by
    obtain ⟨-, Q, hQ⟩ := hInv.deadTh a h
    exact ⟨hσw (Tbl.supports_th hσT hQ).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.1) (hs₀park π hπ)) h)⟩
  have htk : ∀ a ∈ tkn x.prod, a ≠ w ∧ a ≠ u := fun a h =>
    ⟨hdw hInv.tkWait h, hnu (tkn_subset_of_supports hs₀prod h)⟩
  -- the state of the liberal environment
  obtain ⟨sL, hGs, hsL, hsLseen, hsLw⟩ := hInv.libFix
  have hfixL : ∀ a ∈ sL, FinPerm.swap w u a = a := fun a h =>
    hfix a (hdw hsLw h) (fun e => hus (e ▸ hsLseen h))
  have hseenL : ∀ a ∈ sL, a ∈ (x.bind w u).seen := fun a h => by
    show a ∈ x.seen.map _
    rw [FinPerm.mem_map, hβinv, hfixL a h]
    exact hsLseen h
  have hyenv : (x.bind w u).env = x.env := hsL _ fun a h => hfixL a h
  have hgL : FinPerm.swap w u • (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env =
      (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env := lib_part_supports hsL _ fun a h => hfixL a h
  have hlkd : (x.bind w u).pool.lk.dom = x.pool.lk.dom := map_swap_of_fixes hlk
  have hthd : (x.bind w u).pool.th.dom = x.pool.th.dom := map_swap_of_fixes hth
  have hpriv : (x.bind w u).priv = x.priv := map_swap_of_fixes hpv
  have hparkL : (x.bind w u).park.2.2.1.dom = x.park.2.2.1.dom := map_swap_of_fixes hpkL
  have hparkT : (x.bind w u).park.2.1.dom = x.park.2.1.dom := map_swap_of_fixes hpkT
  have htkn : tkn (x.bind w u).prod = tkn x.prod := (tkn_smul _ _).trans (map_swap_of_fixes htk)
  have hfml : ∀ R : Fml, supp R ⊆ sσ → supp R ⊆ s₀ → FinPerm.swap w u • R = R :=
    fun R h1 h2 => supp_supports R _ fun a ha => hfix a (hσw (h1 ha)) (hnu (h2 ha))
  -- a copy of a lock that is free, after the binding
  have hcp : ∀ ℓ R r, (x.bind w u).pool.lk.val ℓ = some (R, .free r) →
      FinPerm.swap w u ℓ = ℓ ∧ ∃ R₀ r₀, x.pool.lk.val ℓ = some (R₀, .free r₀) ∧
        R = FinPerm.swap w u • R₀ := fun ℓ R r h => by
    have hd : ℓ ∈ x.pool.lk.dom := by rw [← hlkd]; exact FMap.mem_dom_of_eq_some h
    have hfℓ := hfix ℓ (hlk ℓ hd).1 (hlk ℓ hd).2
    have h' : ((x.pool.lk.val ℓ).map fun b => FinPerm.swap w u • b) = some (R, .free r) := by
      rw [← FMap.smul_val_of_fix hfℓ]
      exact h
    obtain ⟨⟨R₀, e₀⟩, h0, he⟩ := Option.map_eq_some_iff.1 h'
    refine ⟨hfℓ, ?_⟩
    cases e₀ with
    | held => simp [Prod.smul_mk] at he
    | free r₀ =>
      simp only [Prod.smul_mk, LockE.smul_free, Prod.mk.injEq] at he
      exact ⟨R₀, r₀, h0, he.1.symm⟩
  rw [hyenv]
  exact
    { prodOk := by
        have h := Cfg.prod_smul (FinPerm.swap w u) hInv.prodOk
        rw [← Cfg.slots_smul, hgL] at h
        exact h
      libProd := by rw [hyenv]; exact hInv.libProd
      libFix := ⟨sL, hGs, by rw [hyenv]; exact hsL, hseenL, hsLw.mono_right hwsub⟩
      libThr := by rw [hyenv]; exact hInv.libThr
      ownWait := by rw [hlkd, hthd]; exact hInv.ownWait.mono_right hwsub
      tkWait := by rw [htkn]; exact hInv.tkWait.mono_right hwsub
      privWait := by rw [hpriv]; exact hInv.privWait.mono_right hwsub
      seenG := fun a ha => hseenL a (hGs ha)
      seenD := fun a ha => by
        have ha' : FinPerm.swap w u a ∈ x.seen := by
          have h : a ∈ x.seen.map (FinPerm.swap w u).toEmbedding := ha
          rwa [FinPerm.mem_map, hβinv] at h
        by_cases hau : a = u
        · rw [hau]; exact huD
        by_cases haw : a = w
        · rw [haw, FinPerm.swap_apply_left] at ha'
          exact absurd ha' hus
        rw [hfix a haw hau] at ha'
        exact hInv.seenD ha'
      seenPool := supports_map_smul _ hInv.seenPool
      seenProd := supports_map_smul _ hInv.seenProd
      seenEnv := supports_map_smul _ hInv.seenEnv
      seenWait := fun a ha => by
        obtain ⟨-, h⟩ := LzSt.mem_bind_wait.1 ha
        show a ∈ x.seen.map _
        rw [FinPerm.mem_map, hβinv]
        exact hInv.seenWait h
      seenPriv := Finset.map_subset_map.2 hInv.seenPriv
      conf := ⟨sσ, hsσ, by
        rw [hyenv]; exact hdσ.mono_right (Finset.union_subset_union hwsub (Finset.Subset.refl _))⟩
      libConf := by
        rw [hyenv]
        obtain ⟨s, h1, h2, h3⟩ := hInv.libConf
        exact ⟨s, h1, h2, h3.mono_right (Finset.union_subset_union hwsub (Finset.Subset.refl _))⟩
      noOwn := by
        show Disjoint (own (FinPerm.swap w u • x.prod.1)) _
        rw [hownE]
        exact LzSt.disjoint_bind_wait hInv.noOwn
      parkHeap := by
        show FinPerm.swap w u • x.park.1 = emp
        rw [hInv.parkHeap, NomSepAlg.smul_emp]
      cpLk := fun ℓ R r h hℓ => by
        obtain ⟨-, R₀, r₀, h0, rfl⟩ := hcp ℓ R r h
        rw [hpriv] at hℓ
        have hσℓ := hInv.cpLk ℓ R₀ r₀ h0 hℓ
        rw [hfml R₀ (Tbl.supports_lk hσT hσℓ).2.1 (Tbl.supports_lk hxT h0).2.1]
        exact hσℓ
      cpFree := fun ℓ R r h hℓ => by
        obtain ⟨hfℓ, R₀, r₀, h0, -⟩ := hcp ℓ R r h
        rw [hpriv] at hℓ
        obtain ⟨cl, hcl, hheld⟩ := hInv.cpFree ℓ R₀ r₀ h0 hℓ
        refine ⟨FinPerm.swap w u • cl, ?_, hheld⟩
        show (FinPerm.swap w u • x.prod.2.2.1).val ℓ = _
        rw [FMap.smul_val_of_fix hfℓ, hcl]
        rfl
      deadLk := fun ℓ hℓ => by
        rw [hparkL] at hℓ
        rw [hlkd]
        exact hInv.deadLk ℓ hℓ
      cpTh := fun a ha hpa => by
        rw [hthd] at ha
        rw [hpriv] at hpa
        have hfa := hfix a (hth a ha).1 (hth a ha).2
        obtain ⟨h1, h2, Q, p, h3, h4⟩ := hInv.cpTh a ha hpa
        refine ⟨h1, ?_, FinPerm.swap w u • Q, FinPerm.swap w u • p, ?_, ?_⟩
        · show a ∉ x.pool.pool.dom.map _
          rw [FinPerm.mem_map, FinPerm.inv_apply_of_fixes hfa]
          exact h2
        · show (FinPerm.swap w u • x.pool.th).val a = _
          rw [FMap.smul_val_of_fix hfa, h3]
          rfl
        · rcases h4 with h4 | h4
          · exact Or.inl h4
          · right
            rw [hfml Q (Tbl.supports_th hσT h4).2.1 (Tbl.supports_th hxT h3).2.1]
            exact h4
      deadTh := fun a ha => by
        rw [hparkT] at ha
        rw [hthd]
        exact hInv.deadTh a ha
      privApart := by rw [hpriv]; exact hInv.privApart
      libPrivApart := by rw [hyenv]; exact hInv.libPrivApart
      deadThr := fun a ha => by
        rw [hparkT] at ha
        obtain ⟨h1, h2⟩ := hInv.deadThr a ha
        have hfa := hfix a (hpkT a ha).1 (hpkT a ha).2
        refine ⟨h1, ?_⟩
        show a ∉ x.pool.pool.dom.map _
        rw [FinPerm.mem_map, FinPerm.inv_apply_of_fixes hfa]
        exact h2
      pcFree := by
        rw [hyenv]
        refine Finset.disjoint_left.2 fun a ha hb => ?_
        rcases Finset.mem_union.1 hb with hb | hb
        · obtain ⟨hau, hsw⟩ := LzSt.mem_bind_wait.1 hb
          have hax : a ∉ x.wait := fun h =>
            Finset.disjoint_left.1 hInv.pcFree ha (Finset.mem_union_left _ h)
          rw [hfix a (hnw hax) hau] at hsw
          exact hax hsw
        · exact Finset.disjoint_left.1 hInv.pcFree ha (Finset.mem_union_right _ hb)
      pcD := hInv.pcD
      pcApart := by rw [hlkd, hthd, hpriv, hyenv]; exact hInv.pcApart
      tokOut := hInv.tokOut
      tsLkOut := by rw [hyenv]; exact hInv.tsLkOut
      tsThOut := by rw [hyenv]; exact hInv.tsThOut
      tsOld := by rw [hyenv]; exact hInv.tsOld
      tsEnv := by rw [htkn, hyenv]; exact hInv.tsEnv
      privThr := by rw [hpriv]; exact hInv.privThr
      parkRest := by
        obtain ⟨r₀, hr₀⟩ := hInv.parkRest
        exact ⟨FinPerm.swap w u • r₀, NomSepAlg.join_smul _ hr₀⟩
      parkLk := fun ℓ hℓ => by
        rw [hparkL] at hℓ
        have hfℓ := hfix ℓ (hpkL ℓ hℓ).1 (hpkL ℓ hℓ).2
        obtain ⟨R, hR⟩ := hInv.parkLk ℓ hℓ
        refine ⟨FinPerm.swap w u • R, ?_⟩
        show (FinPerm.swap w u • x.park.2.2.1).val ℓ = _
        rw [FMap.smul_val_of_fix hfℓ, hR]
        rfl
      parkPriv := by
        show Disjoint (tkn (FinPerm.swap w u • x.park)) _
        rw [tkn_smul, hpriv]
        refine Finset.disjoint_left.2 fun a ha hb => ?_
        rw [FinPerm.mem_map, hβinv, hfix a (hpv a hb).1 (hpv a hb).2] at ha
        exact Finset.disjoint_left.1 hInv.parkPriv ha hb
      bdWait := LzSt.bind_made hw ⟨s₀, hs₀, hus₀⟩ hInv.bdWait
      tsLkOld := by rw [hyenv]; exact hInv.tsLkOld
      tsThOld := by rw [hyenv]; exact hInv.tsThOld
      shWait := by
        rw [LzSt.proof_bind_shown_tok hInv.shWait hw ⟨s₀, hs₀, hus₀⟩]
        exact hInv.shWait.mono_right hwsub
      cpRun := fun a ha hpa => by
        rw [hthd] at ha
        rw [hpriv] at hpa
        have hfa := hfix a (hth a ha).1 (hth a ha).2
        show a ∈ x.park.2.2.2.dom.map _
        rw [FinPerm.mem_map, FinPerm.inv_apply_of_fixes hfa]
        exact hInv.cpRun a ha hpa
      deadRun := fun a ha => by
        rw [hparkT] at ha
        have hfa := hfix a (hpkT a ha).1 (hpkT a ha).2
        show a ∈ x.park.2.2.2.dom.map _
        rw [FinPerm.mem_map, FinPerm.inv_apply_of_fixes hfa]
        exact hInv.deadRun a ha
      tkFree := by rw [htkn, hyenv]; exact hInv.tkFree
      gFree := by rw [hyenv]; exact hInv.gFree
      restThr := by
        refine Finset.disjoint_left.2 fun a ha hb => ?_
        have ha' : FinPerm.swap w u a ∈ x.pool.pool.dom := by
          have h : a ∈ x.pool.pool.dom.map (FinPerm.swap w u).toEmbedding := ha
          rwa [FinPerm.mem_map, hβinv] at h
        have hpd : FinPerm.swap w u a ∈ s₀ := FMap.dom_subset_of_supports
          (fun π hπ => congrArg Cfg.pool (hs₀pool π hπ)) ha'
        have hnw' : FinPerm.swap w u a ≠ w := hdw (hInv.restThr.mono_right Finset.subset_union_right) ha'
        have hfa : FinPerm.swap w u (FinPerm.swap w u a) = FinPerm.swap w u a :=
          hfix _ hnw' (hnu hpd)
        have hab : a = FinPerm.swap w u a :=
          (FinPerm.inv_apply_self _ a).symm.trans (FinPerm.inv_apply_of_fixes hfa)
        rw [hab] at hb
        refine Finset.disjoint_left.1 hInv.restThr ha' ?_
        rcases Finset.mem_union.1 hb with hb | hb
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ (hwsub hb)
      libTok := by rw [hyenv]; exact hInv.libTok
      libPrivThr := by rw [hyenv]; exact hInv.libPrivThr
      libOld := by rw [hyenv]; exact hInv.libOld }

theorem LzBack.proof_bind_one
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {w u : 𝔸}
    (hB : LzBack M sem E fz own G bs gh D σ g x D' σ' x')
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (huD : u ∈ D)
    (hpr : PrAt bs (x.bind w u)) :
    LzBack M sem E fz own G bs gh D σ g (x.bind w u) D' σ' x' := by
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, hHeap, hD', hFits⟩ := hB
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
  obtain ⟨huw, hus, -⟩ := LzSt.fresh_of_supp hu
  have hInv' := BackInv.proof_bind_one hownE hInv hw hu huD
  have hbd := LzSt.bind_bound hw hu hP.made
  -- the lists
  have hpre : pre = pre₁ ++ [(w, u)] := by
    have h := hbs.symm.trans hbs₁
    rw [hbd, List.append_cons] at h
    exact List.append_cancel_right h
  subst hpre
  have hρ := bdPerm_append_one pre₁ w u
  obtain ⟨s₀, hs₀, hus₀⟩ := hu
  obtain ⟨hs₀pool, -, -, -, hs₀priv, -, -, hs₀park⟩ := LzSt.supports_iff.1 hs₀
  have hfix : ∀ a, a ≠ w → a ≠ u → FinPerm.swap w u a = a := fun a h1 h2 =>
    FinPerm.swap_apply_of_ne_of_ne h1 h2
  have hnu : ∀ {a}, a ∈ s₀ → a ≠ u := fun h e => hus₀ (e ▸ h)
  have hnw : ∀ {a}, a ∉ x.wait → a ≠ w := fun h e => h (e ▸ hw)
  have hdw : ∀ {A : Finset 𝔸} {a}, Disjoint A x.wait → a ∈ A → a ≠ w := fun hd ha =>
    hnw (Finset.disjoint_left.1 hd ha)
  -- the support of the pool of the source
  obtain ⟨sσ, hsσ, hdσ⟩ := hInv.conf
  have hσw : ∀ {a}, a ∈ sσ → a ≠ w := fun h e =>
    Finset.disjoint_left.1 hdσ h (Finset.mem_union_left _ (e ▸ hw))
  have hσT := Cfg.supports_tbl hsσ
  have hxT := Cfg.supports_tbl hs₀pool
  -- the names that the swap fixes
  have hth : ∀ a ∈ x.pool.th.dom, a ≠ w ∧ a ≠ u := fun a h =>
    ⟨hdw hInv.ownWait (Finset.mem_union_right _ h),
      hnu (FMap.dom_subset_of_supports (Tbl.supports_iff.1 hxT).2 h)⟩
  have hpv : ∀ a ∈ x.priv, a ≠ w ∧ a ≠ u := fun a h => ⟨hdw hInv.privWait h, hnu (hs₀priv h)⟩
  have hpkL : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ≠ w ∧ ℓ ≠ u := fun ℓ h => by
    obtain ⟨-, R, hR⟩ := hInv.deadLk ℓ h
    exact ⟨hσw (Tbl.supports_lk hσT hR).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.2.1) (hs₀park π hπ)) h)⟩
  have hpkT : ∀ a ∈ x.park.2.1.dom, a ≠ w ∧ a ≠ u := fun a h => by
    obtain ⟨-, Q, hQ⟩ := hInv.deadTh a h
    exact ⟨hσw (Tbl.supports_th hσT hQ).1, hnu (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.1) (hs₀park π hπ)) h)⟩
  obtain ⟨sL, hGs, hsL, hsLseen, hsLw⟩ := hInv.libFix
  have hfixL : ∀ a ∈ sL, FinPerm.swap w u a = a := fun a h =>
    hfix a (hdw hsLw h) (fun e => hus (e ▸ hsLseen h))
  have hyenv : (x.bind w u).env = x.env := hsL _ fun a h => hfixL a h
  have hthd : (x.bind w u).pool.th.dom = x.pool.th.dom := map_swap_of_fixes hth
  have hpriv : (x.bind w u).priv = x.priv := map_swap_of_fixes hpv
  have hparkL : (x.bind w u).park.2.2.1.dom = x.park.2.2.1.dom := map_swap_of_fixes hpkL
  have hparkT : (x.bind w u).park.2.1.dom = x.park.2.1.dom := map_swap_of_fixes hpkT
  refine ⟨pre₁, hbs₁, hP₁, ?_, ?_, ?_, ?_, ?_, hD', hFits⟩
  · -- the pool of the target
    obtain ⟨r₀, ph, hj1, hbj, hj2⟩ := hPool.rest
    refine ⟨?_, ?_, ?_, FinPerm.swap w u • r₀, FinPerm.swap w u • ph, NomSepAlg.join_smul _ hj1,
      ?_, ?_⟩
    · rw [hPool.pool, hρ, mul_smul]; rfl
    · rw [hPool.tok, hρ, mul_smul]; rfl
    · rw [hPool.out, hρ, mul_smul]; rfl
    · have h := BigJoin.smul (FinPerm.swap w u) (φ := FinPerm.swap w u) (FinPerm.injective _)
        (f' := fun a => (((x.bind w u).pool.th.val a).map fun e => e.2.part).getD emp)
        (fun a => by
          show (((FinPerm.swap w u • x.pool.th).val (FinPerm.swap w u a)).map
            fun e => e.2.part).getD emp = _
          rw [FMap.smul_val_apply]
          cases x.pool.th.val a with
          | none => exact (NomSepAlg.smul_emp _).symm
          | some e =>
            obtain ⟨Q, e⟩ := e
            cases e with
            | running => exact (NomSepAlg.smul_emp _).symm
            | stopped p => rfl) hbj
      convert h using 2
      rw [hthd, hpriv]
      refine (Eq.trans (Finset.image_congr (g := id) fun a ha => ?_) Finset.image_id).symm
      have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
      exact hfix a (hth a ha').1 (hth a ha').2
    · rw [hρ, mul_smul, mul_smul] at hj2
      exact hj2
  · -- the table of the target
    refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · have h := hTbl.lk ℓ
      rw [hρ, mul_smul] at h
      rw [hpriv, hparkL]
      exact h
    · have h := hTbl.th a
      rw [hρ, mul_smul] at h
      rw [hpriv, hparkT]
      exact h
  · -- the state of the liberal environment of the target
    rw [hyenv]
    have hUD : ((pre₁ ++ [(w, u)]).map Prod.snd).toFinset \ D =
        (pre₁.map Prod.snd).toFinset \ D := by
      ext a
      simp only [Finset.mem_sdiff, List.mem_toFinset, List.map_append, List.mem_append,
        List.map_cons, List.map_nil, List.mem_singleton]
      constructor
      · rintro ⟨h | h, hD⟩
        · exact ⟨h, hD⟩
        · exact absurd (by rw [h]; exact huD) hD
      · rintro ⟨h, hD⟩
        exact ⟨Or.inl h, hD⟩
    obtain ⟨hf1, hf2, hf3⟩ := hLib.free
    exact { hLib with free := ⟨hf1, by rw [← hUD]; exact hf2, by rw [← hUD]; exact hf3⟩ }
  · exact hInv'
  · -- the states of the model
    intro h z hj
    obtain ⟨z', hz'⟩ := hHeap h z hj
    rw [hρ, mul_smul] at hz'
    exact ⟨z', hz'⟩

theorem LzBack.proof_bind
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ g x D' σ' x')
    (hbd : LzBd x l y₀) (hgiven : l.given ⊆ D) (hpr : PrAt bs y₀) :
    LzBack M sem E fz own G bs gh D σ g y₀ D' σ' x' := by
  have hmade : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait := by
    obtain ⟨_, _, hP, -⟩ := hB
    exact hP.made
  induction hbd with
  | one hw hgu hs _ => exact LzBack.proof_bind_one hownE hB hw hs (hgiven hgu) hpr
  | more h hw hgu hs ih =>
    exact LzBack.proof_bind_one hownE
      (ih hgiven (PrAt.unbind hw hs (LzBd.made_keeps h hmade) hpr)) hw hs (hgiven hgu) hpr

theorem BackInv.proof_bind
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env))
    (hbd : LzBd x l y₀) (hgiven : l.given ⊆ D) :
    BackInv sem own G gh D σ y₀ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y₀.env) (E.part y₀.env.env) := by
  induction hbd with
  | one hw hgu hs _ => exact BackInv.proof_bind_one hownE hI hw hs (hgiven hgu)
  | more _ hw hgu hs ih => exact BackInv.proof_bind_one hownE (ih hgiven) hw hs (hgiven hgu)

end

end SSA.V292a0645.SC.Pool
