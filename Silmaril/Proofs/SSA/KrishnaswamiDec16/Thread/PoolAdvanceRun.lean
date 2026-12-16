module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdvanceRun.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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

variable {E : Env 𝔸 W Fml X}

theorem GoodRev.proof_left {D : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hG : GoodRev M sem D σ g) :
    GoodRev M sem D σ₁ g₁ := by
  obtain ⟨z, hF⟩ := hG.fits
  refine ⟨⟨z, hsp.fitsAt_left hside hF⟩, fun t c p ht => ?_⟩
  have h := hG.safe t c p (hsp.pool.left ht)
  have e : σ₁.stopPost sem t = σ.stopPost sem t := by
    unfold Cfg.stopPost
    rw [hsp.tok_left (FMap.mem_dom_of_eq_some ht)]
  rw [e]
  exact h

variable [MulAction (FinPerm 𝔸) E.Q]

theorem Known.proof_whole_sub
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} (hK : Known E D σ q)
    (hF : FitsAt sem σ (E.part q) z) : supp z.1 ⊆ D := by
  have h1 : supp z ⊆ D := supp_subset (hK.supports_whole hsem hF)
  have h2 : supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 := supp_prod (𝔸 := 𝔸) z.1 z.2
  exact (h2 ▸ Finset.subset_union_left).trans h1

theorem SStep.proof_front (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W} (hL : M.LocalAct ⟨k₀, v₀⟩)
    (hK : Known E D σ q) (hF : FitsAt sem σ (E.part q) z)
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ D) :
    ∃ D', SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧ D ⊆ D' ∧
      D' ⊆ D ∪ B₀ ∧ supp h' ⊆ D ∪ B₀ := by
  have hzD : supp z.1 ⊆ D := hK.proof_whole_sub hsem hF
  obtain ⟨e, he, hpe⟩ := Cfg.take_thr hF.prod hs
  have hze : supp (𝔸 := 𝔸) z.1 = supp p.1 ∪ supp e.1 := hW _ _ _ hpe.1
  obtain ⟨w', hj', hact⟩ := ho.move hW hL hpe.1
    (hB.mono_right ((by rw [hze]; exact Finset.subset_union_right : supp e.1 ⊆ supp z.1).trans
      hzD))
  have hvD : supp v₀ ⊆ D := supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S)
    (k := Sum.inl k₀) (v := v₀) (Tree.supports_node_act (Cfg.supports_thr hK.pool hs).2.1))
  have hout : supp (b₀, w') ⊆ D ∪ B₀ := by
    obtain ⟨O, hO, hmem, -, -⟩ := hact
    have h1 := hI _ _ _ hO _ hmem
    rw [Res.supp_mk, ActSig.supp_act] at h1
    intro a ha
    by_cases haB : a ∈ B₀
    · exact Finset.mem_union_right _ haB
    · rcases Finset.mem_union.1 (h1 (Finset.mem_sdiff.2 ⟨ha, haB⟩)) with h | h
      · exact Finset.mem_union_left _ (hvD h)
      · exact Finset.mem_union_left _ (hzD h)
  have hw' : supp (𝔸 := 𝔸) w' = supp h' ∪ supp e.1 := hW _ _ _ hj'
  refine ⟨_, SStep.mk hF hs he hpe hact hj'
    (Finset.disjoint_union_right.2 ⟨hB, hB.mono_right hzD⟩),
    Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
  · intro a ha
    have h1 := @hzD a
    have h2 := @hout a
    simp only [Finset.mem_union] at ha h1 h2 ⊢
    tauto
  · refine Finset.Subset.trans ?_ hout
    rw [supp_prod, hw']
    exact Finset.subset_union_left.trans Finset.subset_union_right

/-- The thread is at another node, or at a result: this is not its step. -/
local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem BStep.proof_base_inv {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s s' : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (hdom : ∀ a, a ∈ σ₂.pool.dom → a = s) (h : BStep M sem σ₂ s' B N l σ₂') :
    ∃ (b : S.Ret k₀) (h' : W), l = .quiet ∧ σ₂' = σ₂.setThr s (κ b) (h', p.2) ∧
      M.LOut k₀ v₀ p.1 B b h' := by
  cases h with
  | base ht hnf hjw hact hjw' hdv hN =>
    obtain rfl := hdom _ (FMap.mem_dom_of_eq_some ht)
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs₂))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨_, _, rfl, rfl, hnf, hdv, _, _, _, hjw, hact, hjw'⟩
  | fork ht _ _ _ _ _ _ =>
    obtain rfl := hdom _ (FMap.mem_dom_of_eq_some ht)
    not_at ht hs₂
  | stop ht _ _ =>
    obtain rfl := hdom _ (FMap.mem_dom_of_eq_some ht)
    not_at ht hs₂
  | stopRest ht _ _ _ =>
    obtain rfl := hdom _ (FMap.mem_dom_of_eq_some ht)
    not_at ht hs₂
  | ret ht =>
    obtain rfl := hdom _ (FMap.mem_dom_of_eq_some ht)
    not_at ht hs₂
  | node ht hn _ =>
    obtain rfl := hdom _ (FMap.mem_dom_of_eq_some ht)
    cases hn <;> not_at ht hs₂

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem proof_alone_tr_keeps
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hout : ∀ a, v.2.2.1.out.val a = none) (h : (W3 M sem E).alone.tr v v') :
    v'.2.2.1 = v.2.2.1 ∧ v.1 ⊆ v'.1 := by
  rcases h with hs | ⟨acc, hm⟩
  · have hs' : EStep M sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1) v v' := hs
    cases hs' with
    | mk _ _ _ => exact ⟨rfl, Finset.subset_union_left.trans Finset.subset_union_left⟩
  · have hm' : EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (fun x B N l x' => BsEnv sem E x B N l acc x') v v' := hm
    cases hm' with
    | mk hF hmE hmv hfit hd =>
      refine ⟨?_, Finset.subset_union_left.trans Finset.subset_union_left⟩
      have hmE' : BsEnv sem E _ _ _ _ acc _ := hmE
      cases hmE' with
      | env _ _ _ _ => rfl
      | take _ ho _ _ _ => cases (hout _).symm.trans ho

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem proof_alone_reach_keeps
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hout : ∀ a, v.2.2.1.out.val a = none) (h : (W3 M sem E).alone.Reach v v') :
    v'.2.2.1 = v.2.2.1 ∧ v.1 ⊆ v'.1 := by
  induction h with
  | refl => exact ⟨rfl, Finset.Subset.refl _⟩
  | tail _ ht ih =>
    obtain ⟨e, hsub⟩ := proof_alone_tr_keeps (fun a => by rw [ih.1]; exact hout a) ht
    exact ⟨e.trans ih.1, ih.2.trans hsub⟩

theorem proof_adv_start
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (c, p)) :
    ∃ (σ₁ σ₂ : Cfg 𝔸 S W Fml X) (g₁ : Part 𝔸 W Fml), Split σ σ₁ σ₂ ∧
      σ₂.pool.val s = some (c, p) ∧ σ₁.pool.val s = none ∧ σ₁.tok.val s = none ∧
      (∀ a, σ₂.out.val a = none) ∧ (∀ a, a ∈ σ₂.pool.dom → a = s) ∧
      BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ ∧ Known (E.idle S sem) D σ₁ (σ₂, g₁, q) ∧
      GoodRev M sem D σ₁ g₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∧ supp g₁.1 ⊆ D := by
  obtain ⟨z, hF⟩ := hG.fits
  have hto : s ∉ σ.out.dom := fun hm =>
    Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hs) hm
  have hsp := Split.start_right hs hto
  obtain ⟨g₁, hside⟩ := hsp.side_exists hF.prod
  obtain ⟨hsD, hc, hp⟩ := Cfg.supports_thr hK.pool hs
  have hσ₁ : Supports (↑D : Set 𝔸) ((σ.dropThr s).dropTok s) :=
    Cfg.supports_dropTok (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 hsD))
      (Finset.mem_coe.2 hsD)
  have hσ₂ : Supports (↑D : Set 𝔸) (Cfg.one (S := S) (X := X) Tbl.nil s c p (σ.tok.val s)) :=
    (Start.known (E := E) ⟨hK.env, hsD, Tbl.supports_nil, hp,
      fun Q hQ => (Cfg.supports_tok hK.pool hQ).2, hK.state⟩ hc).pool
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hg₁' : supp g₁.1 ⊆ D := by
    have h2 : supp (𝔸 := 𝔸) g₁ = supp g₁.1 ∪ supp g₁.2 := supp_prod (𝔸 := 𝔸) g₁.1 g₁.2
    exact (h2 ▸ Finset.subset_union_left).trans (supp_subset hg₁)
  exact ⟨_, _, g₁, hsp, FMap.val_single_self _ _, FMap.val_erase_self _ _,
    FMap.val_erase_self _ _, fun _ => rfl, fun a ha => Finset.mem_singleton.1 ha, hside,
    ⟨hK.env.idle hsem, hσ₁, supports_pair hσ₂ (supports_pair hg₁ hK.state)⟩,
    GoodRev.proof_left hsp hside hG, Cfg.ids_subset hσ₂, hg₁'⟩

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem AdvR.proof_same {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X}
    {x v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : AdvR M E s k₀ v₀ B₀ b₀ h' c' x v) : v.2.1 = x.2.1 ∧ v.2.2.2.2 = x.2.2.2.2 := by
  cases h with
  | mk _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩

theorem AdvF.proof_state {D B₀ : Finset 𝔸} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} {σ₂ : Cfg 𝔸 S W Fml X}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : AdvF M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂ u v) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2.2.2 = π • u.2.2.2.2 := by
  obtain ⟨-, x, ⟨-, -, π, hπ, -, rfl⟩, -, hadv⟩ := h
  exact ⟨π, hπ, hadv.proof_same.2⟩

theorem proof_adv_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D B₀ : Finset 𝔸} (hN : E.Named D) {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} (hL : M.LocalAct ⟨k₀, v₀⟩)
    {σ₂ : Cfg 𝔸 S W Fml X} (hout : ∀ a, σ₂.out.val a = none) :
    Sys.Sim (W3 M sem E).alone (W3 M sem E).alone (AdvF M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂) := by
  have hNi : (E.idle S sem).Named D := hN.idle hsem
  have hfs : Sys.Sim (W3 M sem E).alone (W3 M sem E).alone (FreshRel (E.idle S sem) D B₀) :=
    fresh_sim hW hE hsem hNi B₀
  refine ⟨?_, ?_, ?_⟩
  · rintro u v u' ⟨e, x, hfr, hGx, hadv⟩ hs
    obtain ⟨x', hsx, hfr'⟩ := hfs.step u x u' hfr hs
    obtain ⟨F, -, hFB, ex, hKx⟩ := hfr.known hNi
    obtain ⟨F', -, hFB', ex', hKx'⟩ := hfr'.known hNi
    obtain ⟨v', hsv, hadv'⟩ := hadv.step hW hL hP hGx
      (fun z hz => hFB.symm.mono_right (hKx.proof_whole_sub hsem hz))
      (fun z hz => hFB'.symm.mono_right (hKx'.proof_whole_sub hsem hz))
      (fun B hB _ => hB.mono_right (by rw [ex]; exact Finset.subset_union_right)) hsx
    exact ⟨v', hsv, (proof_alone_tr_keeps (by rw [e]; exact hout) (Or.inl hs)).1.trans e, x', hfr',
      EStep.goodRev (part := fun y : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => y.2.1) hsx hGx,
      hadv'⟩
  · rintro u v acc u' ⟨e, x, hfr, hGx, hadv⟩ hm
    obtain ⟨acc', x', hmx, hacc, hfr'⟩ := hfs.move u x acc u' hfr hm
    obtain ⟨F, -, hFB, ex, hKx⟩ := hfr.known hNi
    obtain ⟨F', -, hFB', ex', hKx'⟩ := hfr'.known hNi
    obtain ⟨v', hmv, hadv'⟩ := hadv.move hW hL hN.known
      (fun z hz => hFB.symm.mono_right (hKx.proof_whole_sub hsem hz))
      (fun z hz => hFB'.symm.mono_right (hKx'.proof_whole_sub hsem hz))
      (fun B hB _ => hB.mono_right (by rw [ex]; exact Finset.subset_union_right)) hmx
    exact ⟨acc', v', hmv, hacc,
      (proof_alone_tr_keeps (by rw [e]; exact hout) (Or.inr ⟨acc, hm⟩)).1.trans e, x', hfr',
      EMove.goodRev (part := fun y : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => y.2.1) hmx hGx,
      hadv'⟩
  · rintro u v ⟨e, x, hfr, hGx, hadv⟩ hb
    have hbx := hfs.bot u x hfr hb
    have e' : v.2.1 = x.2.1 := hadv.proof_same.1
    show v.2.1.AtBot
    rw [e']
    exact hbx

theorem proof_adv_prefix (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N)
    {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} (hL : M.LocalAct ⟨k₀, v₀⟩)
    {v₀' s₁ w₀ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hr : (W3 M sem E).alone.Reach v₀' s₁)
    (hK : Known (E.idle S sem) v₀'.1 v₀'.2.1 v₀'.2.2) (hG : GoodRev M sem v₀'.1 v₀'.2.1 v₀'.2.2.2.1)
    (hout : ∀ a, v₀'.2.2.1.out.val a = none)
    (hadv : AdvR M E s k₀ v₀ B₀ b₀ h' c' v₀' w₀) :
    Disjoint B₀ s₁.1 → ∃ w₁, (W3 M sem E).alone.Reach w₀ w₁ ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' s₁ w₁ := by
  induction hr with
  | refl => exact fun _ => ⟨w₀, Sys.Reach.refl _, hadv⟩
  | @tail y y' hy ht ih =>
    intro hB₀
    obtain ⟨ey, -⟩ := proof_alone_reach_keeps hout hy
    obtain ⟨-, hsub⟩ := proof_alone_tr_keeps (fun a => by rw [ey]; exact hout a) ht
    obtain ⟨w, hw, hadvy⟩ := ih (hB₀.mono_right hsub)
    have hKy : Known (E.idle S sem) y.1 y.2.1 y.2.2 :=
      Known.reach (M := M) (sem := sem) hW hy hK
    have hKy' : Known (E.idle S sem) y'.1 y'.2.1 y'.2.2 :=
      Known.reach (M := M) (sem := sem) hW (hy.tail ht) hK
    have hGy : GoodRev M sem y.1 y.2.1 y.2.2.2.1 :=
      GoodRev.reach (E := E.idle S sem) hy hG
    have hoff : ∀ z, FitsAt sem y.2.1 y.2.2.2.1 z → Disjoint B₀ (supp z.1) := fun z hz =>
      (hB₀.mono_right hsub).mono_right (hKy.proof_whole_sub hsem hz)
    have hoff' : ∀ z, FitsAt sem y'.2.1 y'.2.2.2.1 z → Disjoint B₀ (supp z.1) := fun z hz =>
      hB₀.mono_right (hKy'.proof_whole_sub hsem hz)
    have hfr : ∀ B, Disjoint B y.1 → B ⊆ y'.1 → Disjoint B B₀ := fun B _ hB' =>
      (hB₀.mono_right hB').symm
    rcases ht with hs | ⟨acc, hm⟩
    · obtain ⟨w', hsw, hadv'⟩ := hadvy.step hW hL hP hGy hoff hoff' hfr hs
      exact ⟨w', hw.trans (Sys.Reach.step (S := (W3 M sem E).alone) hsw), hadv'⟩
    · obtain ⟨w', hmw, hadv'⟩ := hadvy.move hW hL hB hoff hoff' hfr hm
      exact ⟨w', hw.trans (Sys.Reach.move (S := (W3 M sem E).alone) hmw), hadv'⟩

section Front

variable {D : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p g₁ : Part 𝔸 W Fml}

theorem proof_adv_setup (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W}
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ D) :
    ∃ D' ga, SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧
      JRel sem E (D', σ.setThr s (κ b₀) (h', p.2), q)
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) ∧
      ∀ Dx, D ⊆ Dx → AdvR M E s k₀ v₀ B₀ b₀ h' (κ b₀) (Dx, σ₁, (σ₂, g₁, q))
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨D', hstep, hDD', hD'sub, hh'⟩ := SStep.proof_front hW hI hsem hL hK hF hs ho hB
  obtain ⟨w₂, hside'⟩ := side_adv hW hL (κ b₀) hs₂ hside ho (hB.mono_right hg₁)
  have hG' := EStep.goodRev (part := E.part) hstep.step hG
  have hdom : (σ₂.setThr s (κ b₀) (h', p.2)).pool.dom = σ₂.pool.dom := by
    simp [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hs₂)]
  refine ⟨D', (w₂, g₁.2), hstep,
    JRel.mk (hsp.setThr_right hs₁ hk₁ _ _) hside' hG'.fits (Finset.Subset.refl _) ?_,
    fun Dx hDx => AdvR.mk hs₂ hout₂ hside hside' ho ?_ ?_⟩
  · rw [hdom]
    exact hids.trans hDD'
  · exact hD'sub.trans (Finset.union_subset_union_left hDx)
  · exact hh'.trans (Finset.union_subset_union_left hDx)

theorem proof_advance_first (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hdom₂ : ∀ a, a ∈ σ₂.pool.dom → a = s)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D)
    (hK₁ : Known (E.idle S sem) D σ₁ (σ₂, g₁, q)) (hG₁ : GoodRev M sem D σ₁ g₁)
    {s₁ s₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hr : (W3 M sem E).alone.Reach (D, σ₁, (σ₂, g₁, q)) s₁) (hb : (W3 M sem E).b s₁ s₂) :
    ∃ u' u₂, SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Reach u' u₂ ∧ JRel sem E u₂ s₂ := by
  obtain ⟨eσ, hDs⟩ := proof_alone_reach_keeps hout₂ hr
  have hb' : EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
      (BsThr M sem E) s₁ s₂ := hb
  cases hb' with
  | mk hF₁ hbs hmv hfit hd =>
    cases hbs with
    | mk bs hside'' =>
      obtain rfl := eσ
      have hBN := bs.made_subset hW
      obtain ⟨b₀, h', rfl, rfl, ho⟩ := bs.proof_base_inv hs₂ hdom₂
      obtain ⟨rfl, -⟩ := hmv.quiet_inv
      have hB₁ := hd.mono_right Finset.subset_union_left
      obtain ⟨D', ga, hstep, hJ, hadv⟩ := proof_adv_setup hW hI hsem hL hK hG hs hsp hs₂ hs₁ hk₁
        hout₂ hside hg₁ hids ho (hB₁.mono_right hDs)
      obtain ⟨w₁, hw₁, hadv₁⟩ := proof_adv_prefix hW hP hsem hK.env.known hL hr hK₁ hG₁ hout₂
        (hadv D (Finset.Subset.refl _)) hB₁
      obtain ⟨u₂, hu₂, hJ₂⟩ := (merge_sim hW hP).reach hJ (Sys3.alone_reach hw₁)
      cases hadv₁ with
      | mk hs₂' _ _ hsideA' _ hDa₁ _ =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hs₂'.symm.trans hs₂))
        obtain rfl := hsideA'.func hside''
        refine ⟨_, u₂, hstep, hu₂, hJ₂.mono (hDa₁.trans ?_)⟩
        exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
          (hBN.trans (Finset.subset_union_right.trans Finset.subset_union_left))

theorem proof_advance_none (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D)
    (hK₁ : Known (E.idle S sem) D σ₁ (σ₂, g₁, q)) (hG₁ : GoodRev M sem D σ₁ g₁)
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅) :
    ∃ (B₀ : Finset 𝔸) (b₀ : S.Ret k₀) (h' : W) (D' : Finset 𝔸) (ga : Part 𝔸 W Fml),
      SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧
      JRel sem E (D', σ.setThr s (κ b₀) (h', p.2), q)
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) ∧
      AdvF M E sem D B₀ s k₀ v₀ b₀ h' (κ b₀) σ₂ (D, σ₁, (σ₂, g₁, q))
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨e, he, hpe⟩ := Cfg.take_thr hF.prod hs
  have hsafe := hG.safe s _ p hs
  have hbase := hsafe.unfold.base k₀ v₀ κ rfl
  have hnf := (hbase emp p.1 (join_emp p.1)).1
  obtain ⟨hne, hout⟩ := hbase e.1 z.1 hpe.1
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 hne
  have hOne : O ≠ ∅ := fun e₀ => htot e.1 z.1 hpe.1 (hO.trans (congrArg some e₀))
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hOne
  obtain ⟨B, ⟨b, w'⟩, rfl, hBd⟩ := Res.exists_rep_disjoint o (D ∪ supp z.1)
  have hBD : Disjoint (B ∩ supp (b, w')) D :=
    (hBd.mono_right Finset.subset_union_left).mono_left Finset.inter_subset_left
  have hact : M.ActStep ⟨k₀, v₀⟩ z.1 (B ∩ supp (b, w')) b w' :=
    ⟨O, hO, by rw [Res.mk_inter_supp]; exact ho, Finset.inter_subset_right,
      (hBd.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left⟩
  obtain ⟨h', hj', -⟩ := hout _ b w' hact hBD
  have hvD : supp v₀ ⊆ D := supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S)
    (k := Sum.inl k₀) (v := v₀) (Tree.supports_node_act (Cfg.supports_thr hK.pool hs).2.1))
  have hLO : M.LOut k₀ v₀ p.1 (B ∩ supp (b, w')) b h' :=
    ⟨hnf, hBD.mono_right hvD, e.1, z.1, w', hpe.1, hact, hj'⟩
  obtain ⟨D', ga, hstep, hJ, hadv⟩ := proof_adv_setup hW hI hsem hL hK hG hs hsp hs₂ hs₁ hk₁
    hout₂ hside hg₁ hids hLO hBD
  refine ⟨_, b, h', D', ga, hstep, hJ, rfl, (D ∪ B ∩ supp (b, w'), σ₁, (σ₂, g₁, q)),
    ⟨Finset.Subset.refl _, hK₁, 1, fun _ _ => rfl, ?_, ?_⟩, hG₁.mono Finset.subset_union_left,
    hadv _ Finset.subset_union_left⟩
  · rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl)]
    exact hBD.symm
  · rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl), one_smul, one_smul]

end Front

section Shows

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [MulAction (FinPerm 𝔸) E.Q] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem JRel.proof_split {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : JRel sem E u v) : Split u.2.1 v.2.1 v.2.2.1 ∧ v.2.2.2.2 = u.2.2 := by
  cases h with
  | mk hsp _ _ _ _ => exact ⟨hsp, rfl⟩

theorem proof_advance_fin (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool}
    (hΦ : ∀ σ' q', Φ (σ', q') → σ'.pool.dom = ∅ ∨ ∀ σ'', Φ (σ'', q'))
    (hd : d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))
    (h : (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d u' := by
  obtain ⟨σ₁, σ₂, g₁, hsp, hs₂, hs₁, hk₁, hout₂, hdom₂, hside, hK₁, hG₁, hids, hg₁⟩ :=
    proof_adv_start hsem hK hG hs
  let Φ₃ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop :=
    fun v => ∃ σ', (d = false → Split σ' v.2.1 v.2.2.1) ∧ Φ (σ', v.2.2.2.2)
  have hJ : JRel sem E (D, σ, q) (D, σ₁, (σ₂, g₁, q)) :=
    JRel.mk hsp hside hG.fits (Finset.Subset.refl _) hids
  have h₃ : (W3 M sem E).joined.Fin Φ₃ d (D, σ₁, (σ₂, g₁, q)) :=
    (split_simRev hW).fin (fun u v hR hu => ⟨u.2.1, fun _ => hR.1.proof_split.1, by
      rw [hR.1.proof_split.2]; exact hu⟩) ⟨hJ, rfl, hG⟩ h
  -- a step of the pool keeps the state of the environment
  have hkeep : d = true → ∀ x y, (W3 M sem E).a x y ∨ (W3 M sem E).b x y → Φ₃ x → Φ₃ y := by
    rintro hd' x y hxy ⟨σ', -, hσ'⟩
    have e : y.2.2.2.2 = x.2.2.2.2 := by
      rcases hxy with ha | hb
      · have ha' : EStep M sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1) x y :=
          ha
        cases ha' with
        | mk _ _ _ => rfl
      · have hb' : EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
            (BsThr M sem E) x y := hb
        cases hb' with
        | mk _ hbs _ _ _ =>
          cases hbs with
          | mk _ _ => rfl
    refine ⟨σ', fun e' => ?_, ?_⟩
    · rw [hd'] at e'
      cases e'
    · rw [e]
      exact hσ'
  have hbot : d = true → ∀ s₁, (W3 M sem E).alone.Reach (D, σ₁, (σ₂, g₁, q)) s₁ →
      ¬ (W3 M sem E).bot₂ s₁ := by
    rintro - s₁ hr ⟨t, p₁, ht⟩
    rw [(proof_alone_reach_keeps hout₂ hr).1] at ht
    have ht' : σ₂.pool.val t = some (⊥, p₁) := ht
    obtain rfl := hdom₂ t (FMap.mem_dom_of_eq_some ht')
    exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (ht'.symm.trans hs₂))).1
  rcases Sys3.fin_first hbot hkeep h₃ with hal | ⟨s₁, s₂, hr, hb, hrest⟩
  · -- the thread takes no step
    obtain ⟨B₀, b₀, h', D', ga, hstep, hJ', hadvF⟩ := proof_advance_none hW hI hsem hL hK hG hs hsp
      hs₂ hs₁ hk₁ hout₂ hside hg₁ hids hK₁ hG₁ htot
    let Φ₄ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop :=
      fun v => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ ∀ σ'', Φ (σ'', π • v.2.2.2.2)
    have h₄ : (W3 M sem E).alone.Fin Φ₄ d
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) := by
      refine (proof_adv_sim hW hE hP hsem hK.env hL hout₂).fin ?_ hadvF hal
      rintro u v hF ⟨σ', hσs, hσ'⟩
      obtain ⟨π, hπ, eq⟩ := hF.proof_state
      have hall : ∀ σ'', Φ (σ'', u.2.2.2.2) := by
        cases d with
        | true => exact fun σ'' => hd rfl σ' σ'' _ hσ'
        | false =>
          have hsp' := hσs rfl
          rw [hF.1] at hsp'
          have hne : σ'.pool.dom ≠ ∅ := Finset.ne_empty_of_mem
            (FMap.mem_dom_of_eq_some (hsp'.pool.right hs₂))
          exact (hΦ σ' _ hσ').resolve_left hne
      refine ⟨π⁻¹, fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha), fun σ'' => ?_⟩
      rw [eq, inv_smul_smul]
      exact hall σ''
    have h₅ : (W3 M sem E).joined.Fin Φ₄ d (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) :=
      Sys3.alone_sim.fin (fun u v e hu => e ▸ hu) rfl h₄
    refine ⟨_, hstep, (merge_sim hW hP).fin ?_ hJ' h₅⟩
    rintro v u hR ⟨π, hπ, hall⟩
    refine ⟨π, hπ, ?_⟩
    have := hall (π • u.2.1)
    rw [hR.proof_split.2] at this
    exact this
  · -- the thread takes a step
    obtain ⟨u', u₂, hstep, hu, hJ₂⟩ := proof_advance_first hW hI hP hsem hL hK hG hs hsp hs₂ hs₁ hk₁
      hout₂ hdom₂ hside hg₁ hids hK₁ hG₁ hr hb
    refine ⟨u', hstep, Sys.Fin.of_reach hu ((merge_sim hW hP).fin ?_ hJ₂ hrest)⟩
    rintro v u hR ⟨σ', hσs, hσ'⟩
    refine ⟨1, fun _ _ => rfl, ?_⟩
    rw [one_smul]
    rw [hR.proof_split.2] at hσ'
    cases d with
    | true => exact hd rfl σ' _ _ hσ'
    | false =>
      obtain rfl := (hσs rfl).func hR.proof_split.1
      exact hσ'

theorem proof_advance_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    (h : (sys M sem E).Inf (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Inf u' := by
  obtain ⟨σ₁, σ₂, g₁, hsp, hs₂, hs₁, hk₁, hout₂, hdom₂, hside, hK₁, hG₁, hids, hg₁⟩ :=
    proof_adv_start hsem hK hG hs
  have hJ : JRel sem E (D, σ, q) (D, σ₁, (σ₂, g₁, q)) :=
    JRel.mk hsp hside hG.fits (Finset.Subset.refl _) hids
  have h₃ : (W3 M sem E).joined.Inf (D, σ₁, (σ₂, g₁, q)) :=
    (split_simRev hW).inf ⟨hJ, rfl, hG⟩ h
  rcases Sys3.inf_first h₃ with hal | ⟨s₁, s₂, hr, hb, hrest⟩
  · obtain ⟨B₀, b₀, h', D', ga, hstep, hJ', hadvF⟩ := proof_advance_none hW hI hsem hL hK hG hs hsp
      hs₂ hs₁ hk₁ hout₂ hside hg₁ hids hK₁ hG₁ htot
    exact ⟨_, hstep, (merge_sim hW hP).inf hJ' (Sys3.alone_sim.inf rfl
      ((proof_adv_sim hW hE hP hsem hK.env hL hout₂).inf hadvF hal))⟩
  · obtain ⟨u', u₂, hstep, hu, hJ₂⟩ := proof_advance_first hW hI hP hsem hL hK hG hs hsp hs₂ hs₁ hk₁
      hout₂ hdom₂ hside hg₁ hids hK₁ hG₁ hr hb
    exact ⟨u', hstep, Sys.Inf.of_reach hu ((merge_sim hW hP).inf hJ₂ hrest)⟩

end Shows

end Pool

end SSA
