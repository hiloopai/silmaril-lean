module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackPub.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackPub.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V30ccd958.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

private theorem supp_whole_shown {Q : Type u} [MulAction (FinPerm 𝔸) Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y Q} {z : Part 𝔸 W Fml}
    (hσ : Supports (↑D : Set 𝔸) σ) (hy : Supports (↑D : Set 𝔸) y)
    (hF : FitsAt sem σ (LzSt.shown y) z) : supp z.1 ⊆ D := by
  have hg : Supports (↑D : Set 𝔸) (LzSt.shown y) := fun π hπ => by
    rw [← LzSt.shown_smul, hy π hπ]
  have h1 : supp z ⊆ D := supp_subset (Cfg.supports_prod hσ hg hF.prod)
  have h2 : supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 := supp_prod (𝔸 := 𝔸) z.1 z.2
  exact (h2 ▸ Finset.subset_union_left).trans h1

theorem proof_backInv_pub (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml} {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {l : MvLbl 𝔸 W Fml Z}
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E F) y l x₁) (hhid : Disjoint l.names y.env.free) :
    BackInvRestAt M sem E own G F gh D σ (LzSt.shown y) z y ∅ ∅ l σ₁ (LzSt.shown x₁) x₁ := by
  intro hInv hσD hyD hF hconf _ hmv _ _ _ _ _
  have hz : supp z.1 ⊆ D := supp_whole_shown hσD hyD hF
  rw [union_emp_supp_eq hz]
  match y, x₁, hp with
  | _, _, @LzPub.rel _ _ _ _ _ _ _ _ _ _ _ _ _ σ₂ g₁ g₁' k q ℓ R r V P sn bd hlk hℓ hprod =>
    have hσ₂ : Supports (↑sn : Set 𝔸) σ₂ := hInv.seenPool
    obtain ⟨hℓs, -, hfr⟩ := Tbl.supports_lk (Cfg.supports_tbl hσ₂) hlk
    have hrs : supp r ⊆ sn := LockE.supp_of_free hfr
    have hnames : (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Z).names ⊆ sn :=
      Finset.union_subset (Finset.singleton_subset_iff.2 hℓs) hrs
    rw [Finset.union_eq_left.2 hnames]
    cases hmv with
    | node hact hnew =>
    cases hact with
    | node _ htact =>
    cases htact with
    | release _ cl _ hheld hj0 hlkσ hpR hj1 hj2 =>
    have hℓdom : ℓ ∈ σ₂.lk.dom := FMap.mem_dom_of_eq_some hlk
    have hR'2 : σ.lk.val ℓ = some (R, .held) := hInv.cpLk ℓ R r hlk hℓ
    have hcl : cl.fml = R := (Prod.mk.inj (Option.some.inj (hlkσ.symm.trans hR'2))).1
    obtain ⟨sc, hsc, hscd⟩ := hInv.conf
    have hRsc : supp R ⊆ sc := (Tbl.supports_lk (Cfg.supports_tbl hsc) hR'2).2.1
    have hJ : Join g₁' r g₁ := Cfg.join_of_lkDel hInv.prodOk hlk hprod
    have hσ₂' : Supports (↑sn : Set 𝔸) (σ₂.withTbl (σ₂.toTbl.lkDel ℓ)) :=
      Cfg.supports_withTbl hσ₂ (Tbl.supports_lkDel (Cfg.supports_tbl hσ₂) hℓs)
    have hℓσ : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hR'2
    have hdomσ : (σ.lk.insert ℓ (cl.fml, LockE.free r)).dom = σ.lk.dom := by
      rw [FMap.dom_insert]
      exact Finset.insert_eq_of_mem hℓσ
    -- a lock of the own table after is a lock before, other than `ℓ`
    have hafter : ∀ ℓ' e, (σ₂.lk.erase ℓ).val ℓ' = some e → ℓ' ≠ ℓ ∧ σ₂.lk.val ℓ' = some e := by
      intro ℓ' e h
      have hne : ℓ' ≠ ℓ := by
        rintro rfl
        rw [FMap.val_erase_self] at h
        cases h
      rw [FMap.val_erase_of_ne _ hne] at h
      exact ⟨hne, h⟩
    exact
      { hInv with
        prodOk := hprod
        seenPool := hσ₂'
        seenProd := Cfg.supports_prod hσ₂' (lib_part_supports hInv.seenEnv) hprod
        ownWait := by
          refine Finset.disjoint_of_subset_left ?_ hInv.ownWait
          refine Finset.union_subset_union ?_ subset_rfl
          show (σ₂.lk.erase ℓ).dom ⊆ _
          rw [FMap.dom_erase]
          exact Finset.erase_subset _ _
        tkWait := Finset.disjoint_of_subset_left (tkn_subset_of_join hJ) hInv.tkWait
        conf := by
          refine ⟨sc ∪ (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Z).names, ?_, ?_⟩
          · have hs₁ : Supports (↑(sc ∪ (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Z).names) :
                Set 𝔸) σ := hsc.mono (by simp)
            refine Cfg.supports_withTbl hs₁ (Tbl.supports_lkIns (Cfg.supports_tbl hs₁)
              (by simp [MvLbl.names, Lbl.names]) (supports_pair ?_ (LockE.supports_free ?_)))
            · rw [hcl]
              exact supports_iff_supp.2 (hRsc.trans Finset.subset_union_left)
            · exact fun a ha => Finset.mem_union_right _ (by simp [MvLbl.names, Lbl.names, ha])
          · exact Finset.disjoint_union_left.2 ⟨hscd, Finset.disjoint_union_right.2 ⟨hconf, hhid⟩⟩
        noOwn := Finset.disjoint_of_subset_left (H.ownSub _ _ _ (part_join_iff.1 hJ).1) hInv.noOwn
        cpLk := by
          intro ℓ' R₁ r₁ h1 hP'
          obtain ⟨hne, h1'⟩ := hafter ℓ' _ h1
          show (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _
          rw [FMap.val_insert_of_ne _ hne]
          exact hInv.cpLk ℓ' R₁ r₁ h1' hP'
        cpFree := by
          intro ℓ' R₁ r₁ h1 hP'
          obtain ⟨hne, h1'⟩ := hafter ℓ' _ h1
          obtain ⟨c₀, hc₀, hh⟩ := hInv.cpFree ℓ' R₁ r₁ h1' hP'
          have hdom' : ℓ' ∈ σ₂.lk.dom := FMap.mem_dom_of_eq_some h1'
          have hdom₁ : ℓ' ∈ (σ₂.lk.erase ℓ).dom := FMap.mem_dom_of_eq_some h1
          refine cell_free_after (cs := (LzSt.shown (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ :
              LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2.2.1.val ℓ') (cells_at hJ ℓ') hc₀ hh ?_
            (LzSt.shown_cell (⟨σ₂.withTbl (σ₂.toTbl.lkDel ℓ), g₁', q, V, P, bd, sn, k⟩ :
              LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h1 rfl hP') ?_
          · rw [LzSt.shown_cell (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ :
              LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h1' rfl hP']
            show (g₁.2.2.1.val ℓ').map _ = _
            rw [hc₀]
            rfl
          · have h0 := cells_at_of_ne hj0 hne
            have h2 := cells_at_of_ne hj2 hne
            have h1 := cells_at hj1 ℓ'
            rw [← h0, ← h2] at h1
            exact h1
        deadLk := by
          intro ℓ' h
          obtain ⟨h1, R₁, h2⟩ := hInv.deadLk ℓ' h
          have hne : ℓ' ≠ ℓ := fun e => h1 (e ▸ hℓdom)
          refine ⟨fun hm => h1 (Finset.mem_of_mem_erase hm), R₁, ?_⟩
          show (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _
          rw [FMap.val_insert_of_ne _ hne]
          exact h2
        privApart := by
          show Disjoint P ((σ.lk.insert ℓ (cl.fml, LockE.free r)).dom ∪ σ.th.dom)
          rw [hdomσ]
          exact hInv.privApart
        libPrivApart := by
          show Disjoint q.priv ((σ.lk.insert ℓ (cl.fml, LockE.free r)).dom ∪ σ.th.dom)
          rw [hdomσ]
          exact hInv.libPrivApart
        pcApart := by
          refine Finset.disjoint_of_subset_right ?_ hInv.pcApart
          intro a ha
          simp only [Finset.mem_union] at ha ⊢
          rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_of_mem_erase ha)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
          · exact Or.inl (Or.inl (Or.inr ha))
          · exact Or.inl (Or.inr ha)
          · exact Or.inr ha
        tsLkOut := by
          intro ℓ' hℓ' R₁ e₁ h
          have h' : (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _ := h
          by_cases hne : ℓ' = ℓ
          · subst hne
            rw [FMap.val_insert_self] at h'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
            obtain ⟨-, hsem⟩ := hInv.tsLkOut ℓ' hℓ' _ _ hlkσ
            exact ⟨Finset.disjoint_of_subset_left (tkn_subset_of_join (join_comm hJ)) hInv.tsEnv,
              hsem⟩
          · rw [FMap.val_insert_of_ne _ hne] at h'
            exact hInv.tsLkOut ℓ' hℓ' R₁ e₁ h'
        tsEnv := Finset.disjoint_of_subset_left (tkn_subset_of_join hJ) hInv.tsEnv
        tsLkOld := by
          intro ℓ' R₁ e₁ h
          have h' : (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _ := h
          by_cases hne : ℓ' = ℓ
          · subst hne
            rw [FMap.val_insert_self] at h'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
            exact Finset.disjoint_of_subset_left (tkn_subset_of_join (join_comm hJ))
              (Finset.disjoint_of_subset_right Finset.subset_union_right hInv.tsEnv)
          · rw [FMap.val_insert_of_ne _ hne] at h'
            exact hInv.tsLkOld ℓ' R₁ e₁ h'
        shWait := by
          have h1 := (supp_tok_left (join_comm hj1)).trans (supp_tok_left hj0)
          have hc : supp (𝔸 := 𝔸) (cell W ℓ (cl.setHeld false)).2 ⊆ insert ℓ (supp R) := by
            refine (supp_snd_subset _).trans ?_
            rw [supp_cell, LCell.setHeld_fml, hcl]
          refine Finset.disjoint_left.2 fun b hb hbV => ?_
          rcases Finset.mem_union.1 ((Finset.ext_iff.1 (supp_tok_join hj2) b).1 hb) with h | h
          · exact Finset.disjoint_left.1 hInv.shWait (h1 h) hbV
          · rcases Finset.mem_insert.1 (hc h) with h | h
            · rw [h] at hbV
              exact Finset.disjoint_left.1 hconf (by simp [MvLbl.names, Lbl.names]) hbV
            · exact Finset.disjoint_left.1 hscd (hRsc h) (Finset.mem_union_left _ hbV)
        tkFree := Finset.disjoint_of_subset_left (tkn_subset_of_join hJ) hInv.tkFree }
  | _, _, @LzPub.stop _ _ _ _ _ _ _ _ _ _ _ _ _ σ₂ g₁ g₁' k k₁ q a Q p r₁ V P sn bd hth ha hsp hj
      hjk hprod =>
    have hσ₂ : Supports (↑sn : Set 𝔸) σ₂ := hInv.seenPool
    obtain ⟨has, -, hst⟩ := Tbl.supports_th (Cfg.supports_tbl hσ₂) hth
    have hps : supp p ⊆ sn := ThrE.supp_of_stopped hst
    have hnames : (MvLbl.node (Lbl.stop a p) : MvLbl 𝔸 W Fml Z).names ⊆ sn :=
      Finset.union_subset (Finset.singleton_subset_iff.2 has) hps
    rw [Finset.union_eq_left.2 hnames]
    have hadom : a ∈ σ₂.th.dom := FMap.mem_dom_of_eq_some hth
    obtain ⟨-, -, Q₀, p₀, h0, hσa⟩ := hInv.cpTh a hadom ha
    rw [hth] at h0
    obtain ⟨rfl, h0'⟩ := Prod.mk.inj (Option.some.inj h0)
    obtain rfl : p = p₀ := ThrE.stopped.inj h0'
    obtain ⟨sc, hsc, hscd⟩ := hInv.conf
    obtain ⟨X, hX1, hX2⟩ := Cfg.join_of_thDel_setRest hInv.prodOk hth hj hprod
    have hX2' : Join X p g₁ := hX2
    -- the tokens parked
    obtain ⟨hk1, hk2, hk3, hk4⟩ := part_join_iff.1 hjk
    have hkh : k.2.1.dom = k₁.2.1.dom := by
      rw [FMap.join_dom hk2]
      exact Finset.union_empty _
    have hkc : k.2.2.1.dom = k₁.2.2.1.dom := by
      rw [FMap.join_dom hk3]
      exact Finset.union_empty _
    have hkW : k₁.1 = emp := by
      have h1 : k.1 = k₁.1 := join_func hk1 (join_emp _)
      rw [← h1]
      exact hInv.parkHeap
    -- the tokens parked are in the rest slot after
    obtain ⟨r₀, hr₀⟩ := hInv.parkRest
    have hr₀' : Join r₀ k₁ r₁ := by
      obtain ⟨bc, hbc1, hbc2⟩ := join_assoc (join_comm hjk) (join_comm hr₀)
      have : bc = r₁ := join_cancel (join_comm hbc2) hj
      rw [this] at hbc1
      exact join_comm hbc1
    have hr₁s : Supports (↑sn : Set 𝔸) r₁ := by
      refine supports_iff_supp.2 ?_
      have := Cfg.supp_rest hσ₂
      rw [part_W1 H.w1 _ _ _ hj] at this
      exact Finset.union_subset_left this
    have hσ₂' : Supports (↑sn : Set 𝔸) ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁) :=
      Cfg.supports_setRest
        (Cfg.supports_withTbl hσ₂ (Tbl.supports_thDel (Cfg.supports_tbl hσ₂) has)) hr₁s
    have hdomσ₂ : ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁).lk.dom ∪
        ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁).th.dom ⊆ σ₂.lk.dom ∪ σ₂.th.dom := by
      refine Finset.union_subset_union subset_rfl ?_
      show (σ₂.th.erase a).dom ⊆ _
      rw [FMap.dom_erase]
      exact Finset.erase_subset _ _
    have htk : tkn g₁' ⊆ tkn g₁ := (tkn_subset_of_join hX1).trans (tkn_subset_of_join hX2')
    have hparkLk : ∀ ℓ ∈ k₁.2.2.1.dom, ∃ R, k₁.2.2.1.val ℓ = some (LCell.full true R) := by
      intro ℓ h
      rw [← cells_at_runTok hjk ℓ]
      exact hInv.parkLk ℓ (by rw [hkc]; exact h)
    have hparkPriv : Disjoint (tkn k₁) P :=
      Finset.disjoint_of_subset_left (tkn_subset_of_join hjk) hInv.parkPriv
    have hkr : k.2.2.2.dom = k₁.2.2.2.dom ∪ {a} := by
      rw [FMap.join_dom hk4]
      rfl
    have hcpRun : ∀ b ∈ (σ₂.th.erase a).dom, b ∉ P → b ∈ k₁.2.2.2.dom := by
      intro b hb hbP
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have h1 : b ∈ k.2.2.2.dom := hInv.cpRun b (Finset.mem_of_mem_erase hb) hbP
      rw [hkr] at h1
      rcases Finset.mem_union.1 h1 with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.1 h) hba
    have hdeadRun : ∀ b ∈ k₁.2.1.dom, b ∈ k₁.2.2.2.dom := by
      intro b hb
      have hb' : b ∈ k.2.1.dom := by rw [hkh]; exact hb
      have h1 : b ∈ k.2.2.2.dom := hInv.deadRun b hb'
      have hba : b ≠ a := fun e => (hInv.deadTh b hb').1 (e ▸ hadom)
      rw [hkr] at h1
      rcases Finset.mem_union.1 h1 with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.1 h) hba
    cases hmv with
    | node hact hnew =>
    cases hact with
    | stop _ Q' _ hjr hσrun htact =>
      cases htact with
      | stop _ Q'' _ hrun hpq hjp =>
      have hrun' : σ.th.val a = some (Q'', ThrE.running) := hrun
      obtain rfl : Q = Q'' := by
        rcases hσa with h | h
        · rw [h] at hrun'
          cases hrun'
        · exact (Prod.mk.inj (Option.some.inj (hrun'.symm.trans h))).1.symm
      have hσadom : a ∈ σ.th.dom := FMap.mem_dom_of_eq_some hrun'
      have hQsc : supp Q ⊆ sc := (Tbl.supports_th (Cfg.supports_tbl hsc) hrun').2.1
      exact
        { hInv with
          prodOk := hprod
          seenPool := hσ₂'
          seenProd := Cfg.supports_prod hσ₂' (lib_part_supports hInv.seenEnv) hprod
          ownWait := Finset.disjoint_of_subset_left hdomσ₂ hInv.ownWait
          tkWait := Finset.disjoint_of_subset_left htk hInv.tkWait
          conf := by
            refine ⟨sc ∪ (MvLbl.node (Lbl.stop a p) : MvLbl 𝔸 W Fml Z).names, ?_, ?_⟩
            · have hs₁ : Supports (↑(sc ∪ (MvLbl.node (Lbl.stop a p) : MvLbl 𝔸 W Fml Z).names) :
                  Set 𝔸) σ := hsc.mono (by simp)
              refine Cfg.supports_withTbl hs₁ (Tbl.supports_thIns (Cfg.supports_tbl hs₁)
                (by simp [MvLbl.names, Lbl.names]) (supports_pair ?_ (ThrE.supports_stopped ?_)))
              · exact supports_iff_supp.2 (hQsc.trans Finset.subset_union_left)
              · exact fun b hb => Finset.mem_union_right _ (by simp [MvLbl.names, Lbl.names, hb])
            · exact Finset.disjoint_union_left.2
                ⟨hscd, Finset.disjoint_union_right.2 ⟨hconf, hhid⟩⟩
          noOwn := Finset.disjoint_of_subset_left ((H.ownSub _ _ _ (part_join_iff.1 hX1).1).trans
            (H.ownSub _ _ _ (part_join_iff.1 hX2').1)) hInv.noOwn
          parkHeap := hkW
          cpFree := by
            intro ℓ' R₁ r₂ h1 hP'
            obtain ⟨c₀, hc₀, hh⟩ := hInv.cpFree ℓ' R₁ r₂ h1 hP'
            have hdom' : ℓ' ∈ σ₂.lk.dom := FMap.mem_dom_of_eq_some h1
            refine cell_free_after (cs := (LzSt.shown (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ :
                LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2.2.1.val ℓ')
              (cells_join_runTok hX1 hX2' ℓ') hc₀ hh ?_
              (LzSt.shown_cell (⟨(σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁, g₁', q, V, P, bd, sn,
                k₁⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h1 rfl hP') ?_
            · rw [LzSt.shown_cell (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ :
                LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h1 rfl hP']
              show (g₁.2.2.1.val ℓ').map _ = _
              rw [hc₀]
              rfl
            · have h2 := cells_at hjp ℓ'
              rw [← cells_at_runTok hjr ℓ'] at h2
              exact h2
          deadLk := fun ℓ h => hInv.deadLk ℓ (by rw [hkc]; exact h)
          cpTh := by
            intro b hb hbP
            have hba : b ≠ a := Finset.ne_of_mem_erase hb
            obtain ⟨h1, h2, Q₁, p₁, h3, h4⟩ := hInv.cpTh b (Finset.mem_of_mem_erase hb) hbP
            refine ⟨h1, h2, Q₁, p₁, ?_, ?_⟩
            · show (σ₂.th.erase a).val b = _
              rw [FMap.val_erase_of_ne _ hba]
              exact h3
            · show (σ.th.insert a (Q, ThrE.stopped p)).val b = none ∨
                (σ.th.insert a (Q, ThrE.stopped p)).val b = _
              rw [FMap.val_insert_of_ne _ hba]
              exact h4
          deadTh := by
            intro b hb
            obtain ⟨h1, Q₁, h2⟩ := hInv.deadTh b (by rw [hkh]; exact hb)
            have hba : b ≠ a := fun e => h1 (e ▸ hadom)
            refine ⟨fun hm => h1 (Finset.mem_of_mem_erase hm), Q₁, ?_⟩
            show (σ.th.insert a (Q, ThrE.stopped p)).val b = _
            rw [FMap.val_insert_of_ne _ hba]
            exact h2
          deadThr := fun b hb => hInv.deadThr b (by rw [hkh]; exact hb)
          privApart := by
            refine Finset.disjoint_left.2 fun b hb hm => ?_
            have hba : b ≠ a := fun e => ha (e ▸ hb)
            have hm' : b ∈ σ.lk.dom ∪ σ.th.dom := by
              simp only [Finset.mem_union] at hm ⊢
              rcases hm with hm | hm
              · exact Or.inl hm
              · right
                have : b ∈ (σ.th.insert a (Q, ThrE.stopped p)).dom := hm
                rw [FMap.dom_insert, Finset.mem_insert] at this
                exact this.resolve_left hba
            exact Finset.disjoint_left.1 hInv.privApart hb hm'
          libPrivApart := by
            have hdomσ : (σ.th.insert a (Q, ThrE.stopped p)).dom = σ.th.dom := by
              rw [FMap.dom_insert]
              exact Finset.insert_eq_of_mem hσadom
            show Disjoint q.priv (σ.lk.dom ∪ (σ.th.insert a (Q, ThrE.stopped p)).dom)
            rw [hdomσ]
            exact hInv.libPrivApart
          pcApart := by
            refine Finset.disjoint_of_subset_right ?_ hInv.pcApart
            intro b hb
            simp only [Finset.mem_union] at hb ⊢
            rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_of_mem_erase hb)))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hb)))
            · exact Or.inl (Or.inl (Or.inr hb))
            · exact Or.inl (Or.inr hb)
            · exact Or.inr hb
          tsThOut := by
            intro b hb Q₁ e₁ h
            have h' : (σ.th.insert a (Q, ThrE.stopped p)).val b = _ := h
            by_cases hba : b = a
            · subst hba
              rw [FMap.val_insert_self] at h'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
              exact Finset.disjoint_of_subset_left (tkn_subset_of_join (join_comm hX2'))
                hInv.tsEnv
            · rw [FMap.val_insert_of_ne _ hba] at h'
              exact hInv.tsThOut b hb Q₁ e₁ h'
          tsEnv := Finset.disjoint_of_subset_left htk hInv.tsEnv
          parkRest := ⟨r₀, hr₀'⟩
          parkLk := hparkLk
          parkPriv := hparkPriv
          tsThOld := by
            intro b Q₁ e₁ h
            have h' : (σ.th.insert a (Q, ThrE.stopped p)).val b = _ := h
            by_cases hba : b = a
            · subst hba
              rw [FMap.val_insert_self] at h'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
              exact Finset.disjoint_of_subset_left (tkn_subset_of_join (join_comm hX2'))
                (Finset.disjoint_of_subset_right Finset.subset_union_right hInv.tsEnv)
            · rw [FMap.val_insert_of_ne _ hba] at h'
              exact hInv.tsThOld b Q₁ e₁ h'
          shWait := Finset.disjoint_of_subset_left
            ((supp_tok_left (join_comm hjp)).trans (supp_tok_left hjr)) hInv.shWait
          cpRun := hcpRun
          deadRun := hdeadRun
          tkFree := Finset.disjoint_of_subset_left htk hInv.tkFree }
    | gone _ Q' _ hjg hnone hpq =>
      have hpe : p = emp := part_emp_of_gone hX1 hX2' hsp ha
        (hjg : Join (markHeld ((σ₂.lk.dom \ P).filter fun ℓ =>
            (σ₂.lk.val ℓ).map (fun e => e.2.isHeld) = some false) (stripTok P g₁')) (runTok W a Q')
          (markHeld ((σ₂.lk.dom \ P).filter fun ℓ =>
              (σ₂.lk.val ℓ).map (fun e => e.2.isHeld) = some false) (stripTok P g₁)))
      exact
        { hInv with
          prodOk := hprod
          seenPool := hσ₂'
          seenProd := Cfg.supports_prod hσ₂' (lib_part_supports hInv.seenEnv) hprod
          ownWait := Finset.disjoint_of_subset_left hdomσ₂ hInv.ownWait
          tkWait := Finset.disjoint_of_subset_left htk hInv.tkWait
          noOwn := Finset.disjoint_of_subset_left ((H.ownSub _ _ _ (part_join_iff.1 hX1).1).trans
            (H.ownSub _ _ _ (part_join_iff.1 hX2').1)) hInv.noOwn
          parkHeap := hkW
          cpFree := by
            intro ℓ' R₁ r₂ h1 hP'
            obtain ⟨c₀, hc₀, hh⟩ := hInv.cpFree ℓ' R₁ r₂ h1 hP'
            have hdom' : ℓ' ∈ σ₂.lk.dom := FMap.mem_dom_of_eq_some h1
            refine cell_free_after (cs := (LzSt.shown (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ :
                LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2.2.1.val ℓ')
              (cells_join_runTok hX1 hX2' ℓ') hc₀ hh ?_
              (LzSt.shown_cell (⟨(σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁, g₁', q, V, P, bd, sn,
                k₁⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h1 rfl hP') ?_
            · rw [LzSt.shown_cell (⟨σ₂, g₁, q, V, P, bd, sn, k⟩ :
                LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h1 rfl hP']
              show (g₁.2.2.1.val ℓ').map _ = _
              rw [hc₀]
              rfl
            · have hpc : p.2.2.1.val ℓ' = none := by
                rw [hpe]
                rfl
              rw [hpc]
              exact OJoin.none_left_iff.2 (cells_at_runTok hjg ℓ')
          deadLk := fun ℓ h => hInv.deadLk ℓ (by rw [hkc]; exact h)
          cpTh := by
            intro b hb hbP
            have hba : b ≠ a := Finset.ne_of_mem_erase hb
            obtain ⟨h1, h2, Q₁, p₁, h3, h4⟩ := hInv.cpTh b (Finset.mem_of_mem_erase hb) hbP
            refine ⟨h1, h2, Q₁, p₁, ?_, h4⟩
            show (σ₂.th.erase a).val b = _
            rw [FMap.val_erase_of_ne _ hba]
            exact h3
          deadTh := by
            intro b hb
            obtain ⟨h1, Q₁, h2⟩ := hInv.deadTh b (by rw [hkh]; exact hb)
            exact ⟨fun hm => h1 (Finset.mem_of_mem_erase hm), Q₁, h2⟩
          deadThr := fun b hb => hInv.deadThr b (by rw [hkh]; exact hb)
          pcApart := by
            refine Finset.disjoint_of_subset_right ?_ hInv.pcApart
            intro b hb
            simp only [Finset.mem_union] at hb ⊢
            rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_of_mem_erase hb)))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hb)))
            · exact Or.inl (Or.inl (Or.inr hb))
            · exact Or.inl (Or.inr hb)
            · exact Or.inr hb
          tsEnv := Finset.disjoint_of_subset_left htk hInv.tsEnv
          parkRest := ⟨r₀, hr₀'⟩
          parkLk := hparkLk
          parkPriv := hparkPriv
          shWait := Finset.disjoint_of_subset_left (supp_tok_left hjg) hInv.shWait
          cpRun := hcpRun
          deadRun := hdeadRun
          tkFree := Finset.disjoint_of_subset_left htk hInv.tkFree }
    | node hpl _ => exact hpl.elim

end

end SSA.V30ccd958.SC.Pool
