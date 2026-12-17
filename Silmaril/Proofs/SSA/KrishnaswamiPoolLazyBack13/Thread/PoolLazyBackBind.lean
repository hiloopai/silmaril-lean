module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyProph.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackBind.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
theorem proof_bdPerm_append_one (pre : List (𝔸 × 𝔸)) (w u : 𝔸) :
    bdPerm (pre ++ [(w, u)]) = bdPerm pre * FinPerm.swap w u := by
  simp [bdPerm, List.map_append, List.prod_append]

omit [Infinite 𝔸] in
theorem proof_map_swap_of_fixes {A : Finset 𝔸} {w u : 𝔸} (h : ∀ a ∈ A, a ≠ w ∧ a ≠ u) :
    A.map (FinPerm.swap w u).toEmbedding = A :=
  FinPerm.map_eq_of_fixes fun a ha => FinPerm.swap_apply_of_ne_of_ne (h a ha).1 (h a ha).2

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem FMap.proof_smul_val_of_fix {β : Type*} [SMul (FinPerm 𝔸) β] {π : FinPerm 𝔸} {m : FMap 𝔸 β}
    {a : 𝔸} (h : π a = a) : (π • m).val a = (m.val a).map fun b => π • b := by
  rw [FMap.smul_val, FinPerm.inv_apply_of_fixes h]

omit [Infinite 𝔸] in
theorem LzSt.proof_disjoint_bind_wait {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q}
    {w u : 𝔸} {A : Finset 𝔸} (h : Disjoint A x.wait) :
    Disjoint (A.map (FinPerm.swap w u).toEmbedding) (x.bind w u).wait := by
  rw [Finset.disjoint_left]
  intro a ha haw
  rw [FinPerm.mem_map, FinPerm.swap_inv] at ha
  exact Finset.disjoint_left.1 h ha (LzSt.mem_bind_wait.1 haw).2

omit [Infinite 𝔸] in
theorem proof_tkn_smul (π : FinPerm 𝔸) (p : Part 𝔸 W Fml) :
    tkn (π • p) = (tkn p).map π.toEmbedding := by
  simp only [tkn, Finset.map_union]
  rfl

theorem proof_tkn_subset_of_supports {p : Part 𝔸 W Fml} {s : Finset 𝔸}
    (h : Supports (↑s : Set 𝔸) p) : tkn p ⊆ s := by
  have h1 : Supports (↑s : Set 𝔸) p.2.1 := fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.1) (h π hπ)
  have h2 : Supports (↑s : Set 𝔸) p.2.2.1 := fun π hπ =>
    congrArg (fun q : Part 𝔸 W Fml => q.2.2.1) (h π hπ)
  have h3 : Supports (↑s : Set 𝔸) p.2.2.2 := fun π hπ =>
    congrArg (fun q : Part 𝔸 W Fml => q.2.2.2) (h π hπ)
  unfold tkn
  exact Finset.union_subset (Finset.union_subset (FMap.dom_subset_of_supports h1)
    (FMap.dom_subset_of_supports h2)) (FMap.dom_subset_of_supports h3)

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
  have hbd := LzSt.bind_bound hw hu hP.made
  have hwsub : (x.bind w u).wait ⊆ x.wait := (LzSt.bind_wait_ssub hw hu).1.subset
  -- the lists
  have hpre : pre = pre₁ ++ [(w, u)] := by
    have h := hbs.symm.trans hbs₁
    rw [hbd, List.append_cons] at h
    exact List.append_cancel_right h
  subst hpre
  have hρ := proof_bdPerm_append_one pre₁ w u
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
    ⟨hdw hInv.tkWait h, hnu (proof_tkn_subset_of_supports hs₀prod h)⟩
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
  have hlkd : (x.bind w u).pool.lk.dom = x.pool.lk.dom := proof_map_swap_of_fixes hlk
  have hthd : (x.bind w u).pool.th.dom = x.pool.th.dom := proof_map_swap_of_fixes hth
  have hpriv : (x.bind w u).priv = x.priv := proof_map_swap_of_fixes hpv
  have hparkL : (x.bind w u).park.2.2.1.dom = x.park.2.2.1.dom := proof_map_swap_of_fixes hpkL
  have hparkT : (x.bind w u).park.2.1.dom = x.park.2.1.dom := proof_map_swap_of_fixes hpkT
  have htkn : tkn (x.bind w u).prod = tkn x.prod := (proof_tkn_smul _ _).trans (proof_map_swap_of_fixes htk)
  have hfml : ∀ R : Fml, supp R ⊆ sσ → supp R ⊆ s₀ → FinPerm.swap w u • R = R :=
    fun R h1 h2 => supp_supports R _ fun a ha => hfix a (hσw (h1 ha)) (hnu (h2 ha))
  -- a copy of a lock that is free, after the binding
  have hcp : ∀ ℓ R r, (x.bind w u).pool.lk.val ℓ = some (R, .free r) →
      FinPerm.swap w u ℓ = ℓ ∧ ∃ R₀ r₀, x.pool.lk.val ℓ = some (R₀, .free r₀) ∧
        R = FinPerm.swap w u • R₀ := fun ℓ R r h => by
    have hd : ℓ ∈ x.pool.lk.dom := by rw [← hlkd]; exact FMap.mem_dom_of_eq_some h
    have hfℓ := hfix ℓ (hlk ℓ hd).1 (hlk ℓ hd).2
    have h' : ((x.pool.lk.val ℓ).map fun b => FinPerm.swap w u • b) = some (R, .free r) := by
      rw [← FMap.proof_smul_val_of_fix hfℓ]
      exact h
    obtain ⟨⟨R₀, e₀⟩, h0, he⟩ := Option.map_eq_some_iff.1 h'
    refine ⟨hfℓ, ?_⟩
    cases e₀ with
    | held => simp [Prod.smul_mk] at he
    | free r₀ =>
      simp only [Prod.smul_mk, LockE.smul_free, Prod.mk.injEq] at he
      exact ⟨R₀, r₀, h0, he.1.symm⟩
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
  · -- the invariants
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
          exact LzSt.proof_disjoint_bind_wait hInv.noOwn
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
          rw [FMap.proof_smul_val_of_fix hfℓ, hcl]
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
            rw [FMap.proof_smul_val_of_fix hfa, h3]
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
        pcIn := hInv.pcIn
        pcD := hInv.pcD
        pcApart := by rw [hlkd, hthd, hpriv, hyenv]; exact hInv.pcApart
        rtOut := hInv.rtOut
        rtIn := hInv.rtIn
        tsThr := hInv.tsThr
        tsLkIn := hInv.tsLkIn
        tsThIn := hInv.tsThIn
        tsLkOut := by rw [hyenv]; exact hInv.tsLkOut
        tsThOut := by rw [hyenv]; exact hInv.tsThOut
        tsOld := by rw [hyenv]; exact hInv.tsOld
        tsEnv := by rw [htkn, hyenv]; exact hInv.tsEnv }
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

end SSA.V35c1ddb8.SC.Pool
