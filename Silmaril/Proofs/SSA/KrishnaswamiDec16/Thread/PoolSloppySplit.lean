module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppySplit.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppySplit.lean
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

theorem proof_safeD_base_local (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {Ks B : Finset 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g₀ w w' h' : W} {b : S.Ret k}
    (hs : M.SafeDRev sem Q Sp Ks (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hp : supp p ⊆ Ks) (hj : Join p.1 g₀ w) (hact : M.ActStep ⟨k, v⟩ w B b w')
    (hj' : Join h' g₀ w') (hB : Disjoint B Ks) :
    M.SafeDRev sem Q Sp (Ks ∪ B) (κ b) (h', p.2) ∧ supp ((h', p.2) : Part 𝔸 W Fml) ⊆ Ks ∪ B := by
  have hF := hs.unfold
  have hv : supp v ⊆ Ks := supp_subset
    (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) hF.sup)
  have ep : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
  have hp1 : supp p.1 ⊆ Ks := fun x hx => hp (ep ▸ Finset.mem_union_left _ hx)
  have hp2 : supp p.2 ⊆ Ks := fun x hx => hp (ep ▸ Finset.mem_union_right _ hx)
  obtain ⟨hnf, hstep⟩ := hF.base k v κ rfl emp p.1 (join_emp p.1)
  obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
  obtain ⟨O₂, hO₂, hmem₂⟩ := (hM ⟨k, v⟩).move hnf hj hO hmem hBsub
    (by rw [ActSig.supp_act]; exact hB.mono_right hv) hBw hj' (join_emp p.1) (join_emp h')
    (by rw [supp_emp]; exact Finset.disjoint_empty_right _)
  have h1 := hI _ _ O₂ hO₂ _ hmem₂
  rw [Res.supp_mk, ActSig.supp_act] at h1
  have hbh : supp (b, h') ⊆ Ks ∪ B := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ hxB
    · rcases Finset.mem_union.1 (h1 (Finset.mem_sdiff.2 ⟨hx, hxB⟩)) with h2 | h2
      · exact Finset.mem_union_left _ (hv h2)
      · exact Finset.mem_union_left _ (hp1 h2)
  have hw := hW _ _ _ hj
  have hw' := hW _ _ _ hj'
  have hB' : B ⊆ supp (b, h') := by
    intro x hx
    have h2 := hBsub hx
    rw [supp_prod, hw'] at h2
    rw [supp_prod]
    have h3 : x ∉ supp g₀ := fun hg =>
      Finset.disjoint_left.1 hBw hx (by rw [hw]; exact Finset.mem_union_right _ hg)
    simp only [Finset.mem_union] at h2 ⊢
    tauto
  have hBp : Disjoint B (supp p.1) :=
    hBw.mono_right (by rw [hw]; exact Finset.subset_union_left)
  obtain ⟨h'', hj'', hsafe⟩ := hstep B b h' ⟨O₂, hO₂, hmem₂, hB', hBp⟩ hB
  obtain rfl : h'' = h' := join_func (join_emp h'') hj''
  rw [supp_prod] at hbh
  refine ⟨hsafe.weaken (Finset.union_subset
    (Finset.union_subset Finset.subset_union_left (hp1.trans Finset.subset_union_left))
    (by rw [supp_prod]; exact hbh)) hQ hSp, ?_⟩
  have e : supp (𝔸 := 𝔸) ((h'', p.2) : Part 𝔸 W Fml) = supp h'' ∪ supp p.2 := supp_prod h'' p.2
  rw [e]
  exact Finset.union_subset (Finset.subset_union_right.trans hbh)
    (hp2.trans Finset.subset_union_left)

section Rel

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_atThr_congr {σ τ : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : τ.pool.val t = σ.pool.val t) :
    AtThr τ t ↔ AtThr σ t := by
  unfold AtThr
  rw [h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem AtThr.proof_atEnd {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : AtThr σ t) : σ.AtEnd t := by
  obtain ⟨c, p, ht, k, v, κ, rfl⟩ := h
  exact ⟨_, p, _, ht, Tree.cut_thr k v κ⟩

variable {s t : 𝔸} {D₀ D B N : Finset 𝔸} {σ σ₀ σ' : Cfg 𝔸 S W Fml X} {b b' : Option ℕ}
  {K : KMap 𝔸} {q : E.Q} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q} {acc : Bool}
  {z : Part 𝔸 W Fml}

theorem UCore.proof_front (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v) (hne : ¬ v.2.1.AtEnd s)
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) (hacc : acc = true → F q)
    (hI' : GInv M sem E (D ∪ N ∪ supp z.1, σ', (b, K.add s B, q))) :
    ∃ v', (segMark M sem E F s).move v acc v' ∧
      UCore M sem E F s D₀ (D ∪ N ∪ supp z.1, σ', (b, K.add s B, q)) v' := by
  cases hC with
  | @mk _ U _ σ₁ σ₂ g₁ _ _ _ K₂ k hsp hside hI₀ h1 hids hkle hsafe hD₀U hUD hKU hKsU =>
    have hss : s ∈ σ₁.pool.dom := by rw [h1]; exact Finset.mem_singleton_self s
    obtain ⟨⟨cs, ps⟩, hcs⟩ := FMap.mem_dom_iff.1 hss
    have hKD : ∀ t, K.get t ⊆ D := KMap.get_subset (ghost_supports_iff.1 hI₀.known.state).1
    obtain ⟨σ₁', hs', hsp'⟩ := hst.split_left hsp hside hF hcs
    have hF₁ := hsp.fitsAt_left hside hF
    rcases Tree.thr_cases cs with rfl | ⟨x, rfl⟩ | ⟨k₀, v₀, κ₀, rfl⟩ | ⟨k₀, v₀, κ₀, rfl⟩
    · exact (hs'.not_bot hcs).elim
    · exact (hne ⟨_, ps, _, hcs, Tree.cut_ret x⟩).elim
    · obtain ⟨e, z', b₀, w', h', -, hj, hact, hj', -, rfl⟩ := hs'.base_inv hcs
      obtain ⟨hsafe₀, hps, hk⟩ := hsafe _ ps hcs
      have hBK : Disjoint B (K.get s) := hd.mono_right ((hKD s).trans Finset.subset_union_left)
      obtain ⟨hsf, hsup⟩ := proof_safeD_base_local hW hM hI (fun _ _ _ => Set.Subset.rfl)
        (fun _ _ _ => Set.Subset.rfl) hsafe₀ hps hj.1 hact hj' hBK
      refine ⟨(D ∪ N ∪ supp z.1, σ₁.setThr s (κ₀ b₀) (h', ps.2),
          ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)),
        Or.inr (Or.inl ⟨⟨k₀, v₀, κ₀, ps, z, B, N, hcs, hF₁, hs', hd, rfl, rfl⟩, hacc⟩),
        UCore.mk (U := U) (k := k) hsp' hside hI' ?_ ?_ ?_ ?_ hD₀U ?_ ?_ ?_⟩
      · show (σ₁.pool.insert s _).dom = {s}
        rw [FMap.dom_insert, h1, Finset.insert_eq_of_mem (Finset.mem_singleton_self s)]
      · exact hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · intro t hts
        rw [KMap.get_add_of_ne K hts]
        exact hkle t hts
      · intro c p hcp
        rw [show (σ₁.setThr s (κ₀ b₀) (h', ps.2)).pool.val s = some (κ₀ b₀, (h', ps.2))
          from FMap.val_insert_self _ _ _] at hcp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcp)
        rw [KMap.get_add_self]
        exact ⟨hsf, hsup, hk⟩
      · exact hUD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · rw [Cfg.hole_setThr]
        exact hKU
      · rw [KMap.get_add_self]
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
        rcases Finset.mem_union.1 hx1 with hx1 | hx1
        · exact hKsU (Finset.mem_inter.2 ⟨hx1, hx2⟩)
        · exact (Finset.disjoint_left.1 hd hx1 (Finset.mem_union_left _ (hUD hx2))).elim
    · exact (hne ⟨_, ps, _, hcs, Tree.cut_thr k₀ v₀ κ₀⟩).elim

theorem UCore.proof_back (hW : NomSepAlg.W1 𝔸 W)
    (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v) (hts : s ≠ t)
    (hx : Exch M sem K t σ σ₀) (hF : FitsAt sem σ₀ (E.part q) z)
    (hst : Step M sem σ₀ (E.part q) t B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hbud : BudStep (AtThr σ t ∧ ¬ F q) b b') (hacc : acc = true → F q)
    (hI' : GInv M sem E (D ∪ N ∪ supp z.1, σ', (b', K.add t B, q))) :
    ∃ v', (segMark M sem E F s).move v acc v' ∧
      UCore M sem E F s D₀ (D ∪ N ∪ supp z.1, σ', (b', K.add t B, q)) v' := by
  cases hC with
  | @mk _ U _ σ₁ σ₂ g₁ _ _ _ K₂ k hsp hside hI₀ h1 hids hkle hsafe hD₀U hUD hKU hKsU =>
    have hss : s ∈ σ₁.pool.dom := by rw [h1]; exact Finset.mem_singleton_self s
    have hKD : ∀ t, K.get t ⊆ D := KMap.get_subset (ghost_supports_iff.1 hI₀.known.state).1
    have hG₀ : GInv M sem E (D, σ₀, (b, K, q)) := hx.inv hI₀
    have hone : ∀ {τ₁ : Cfg 𝔸 S W Fml X} {a : 𝔸} {cp : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml},
        τ₁.pool.dom = {s} → τ₁.pool.val a = some cp → a = s := fun h e =>
      Finset.mem_singleton.1 (h ▸ FMap.mem_dom_of_eq_some e)
    obtain ⟨⟨c, p⟩, hc⟩ := FMap.mem_dom_iff.1 hst.mem_pool
    have ht₂ : t ∈ σ₂.pool.dom := by
      have htσ : t ∈ σ.pool.dom := hx.pool_dom ▸ hst.mem_pool
      obtain ⟨cp, hcp⟩ := FMap.mem_dom_iff.1 htσ
      rcases hsp.pool.cases hcp with ⟨h₁, -⟩ | ⟨h₂, -⟩
      · exact (hts (hone h1 h₁).symm).elim
      · exact FMap.mem_dom_of_eq_some h₂
    obtain ⟨σ₀₂, hx₂, hsp₀, hside₀, hdom₀, hout₀⟩ := hx.split_right hsp ht₂ (hkle t (Ne.symm hts)) hside
    have hs₂₀ : σ₀₂.pool.val t = some (c, p) := by
      rcases hsp₀.pool.cases hc with ⟨h₁, -⟩ | ⟨h₂, -⟩
      · exact (hts (hone h1 h₁).symm).elim
      · exact h₂
    obtain ⟨σ₂', g₁', l, σ₁', hb, hside', hmv, hsp'⟩ :=
      hst.split_rightRev hW hsp₀ hside₀ hF (hG₀.good.safe t c p hc)
        (hd.mono_right Finset.subset_union_left) hs₂₀
    obtain ⟨z', hF'⟩ := hI'.good.fits
    have hF₁ : FitsAt sem σ₁ g₁ z := hsp₀.fitsAt_left hside₀ hF
    obtain ⟨cp₂, hcp₂⟩ := FMap.mem_dom_iff.1 ht₂
    have hbud' : BudStep (AtThr σ₂ t ∧ ¬ F q) b b' :=
      hbud.congr (and_congr (proof_atThr_congr (hcp₂.trans (hsp.pool.right hcp₂).symm)).symm Iff.rfl)
    have hmES : SlMove M sem E F (b, K₂, σ₂, g₁, q) B N l acc (b', K₂.add t B, σ₂', g₁', q) :=
      SlMove.thr hx₂ hb hside' hbud' hacc
    have hmove₁ : (sys M sem (E.sloppy M sem F)).move
        (D, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) acc
        (D ∪ N ∪ supp z.1, σ₁', ((b', K₂.add t B, σ₂', g₁', q) : (E.sloppy M sem F).Q)) :=
      EMove.mk (part := (E.sloppy M sem F).part)
        (mv := fun x B N l x' => (E.sloppy M sem F).move x B N l acc x')
        (q := ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q))
        (q' := ((b', K₂.add t B, σ₂', g₁', q) : (E.sloppy M sem F).Q))
        hF₁ hmES hmv ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd
    have hB : Disjoint B D := hd.mono_right Finset.subset_union_left
    refine ⟨_, Or.inl hmove₁, UCore.mk (U := U ∪ B) (k := k) hsp' hside' hI' ?_ ?_ ?_ ?_
      (hD₀U.trans Finset.subset_union_left) ?_ ?_ ?_⟩
    · rw [hmv.pool_eq]
      exact h1
    · intro a ha
      have h3 := hb.ids ha
      rw [hdom₀, hout₀] at h3
      rcases Finset.mem_union.1 h3 with h3 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hids h3))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
    · intro t' ht'
      exact KMap.add_mono (hkle t' ht') t B
    · intro c' p' hcp
      rw [hmv.pool_eq] at hcp
      rw [Cfg.stopPost_congr (hmv.tok_of hF₁.out hss), KMap.get_add_of_ne K hts]
      exact hsafe c' p' hcp
    · exact Finset.union_subset
        (hUD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (hst.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left))
    · exact Known.made hKU hmES (hmv.setThr hss ⊥ (emp, k))
    · rw [KMap.get_add_of_ne K hts]
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
      rcases Finset.mem_union.1 hx2 with hx2 | hx2
      · exact hKsU (Finset.mem_inter.2 ⟨hx1, hx2⟩)
      · exact (Finset.disjoint_left.1 hB hx2 (hKD s hx1)).elim

theorem UCore.proof_spin (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v) {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p))
    (hacc : acc = true → F q) : (segMark M sem E F s).move v acc v := by
  cases hC with
  | @mk _ U _ σ₁ σ₂ g₁ _ _ _ K₂ k hsp hside hI₀ h1 hids hkle hsafe hD₀U hUD hKU hKsU =>
    rcases hsp.pool.cases ht with ⟨h₁, -⟩ | ⟨h₂, -⟩
    · obtain rfl : t = s := Finset.mem_singleton.1 (h1 ▸ FMap.mem_dom_of_eq_some h₁)
      exact Or.inr (Or.inr ⟨⟨p, h₁⟩, rfl, hacc⟩)
    · obtain ⟨z, hF⟩ := hI₀.good.fits
      have hF₁ : FitsAt sem σ₁ g₁ z := hsp.fitsAt_left hside hF
      have hz : supp z.1 ⊆ D := hI₀.known.supp_whole hF
      have hmES : SlMove M sem E F (b, K₂, σ₂, g₁, q) ∅ ∅ .quiet acc (b, K₂, σ₂, g₁, q) :=
        SlMove.bot h₂ hacc
      have hmove₁ : (sys M sem (E.sloppy M sem F)).move
          (D, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) acc
          (D ∪ ∅ ∪ supp z.1, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) :=
        EMove.mk (part := (E.sloppy M sem F).part)
          (mv := fun x B N l x' => (E.sloppy M sem F).move x B N l acc x')
          (q := ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q))
          (q' := ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q))
          hF₁ hmES (Move.quiet rfl) ⟨z, hF₁⟩ (Finset.disjoint_empty_left _)
      have eD : D ∪ ∅ ∪ supp z.1 = D := by
        rw [Finset.union_empty, Finset.union_eq_left.2 hz]
      rw [eD] at hmove₁
      exact Or.inl hmove₁

theorem UCore.proof_env (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hmove : (sys M sem E.ghost).move (D, σ, (b, K, q)) acc u') (hI' : GInv M sem E u') :
    ∃ v', (segMark M sem E F s).move v acc v' ∧ UCore M sem E F s D₀ u' v' := by
  cases hC with
  | @mk _ U _ σ₁ σ₂ g₁ _ _ _ K₂ k hsp hside hI₀ h1 hids hkle hsafe hD₀U hUD hKU hKsU =>
    have hss : s ∈ σ₁.pool.dom := by rw [h1]; exact Finset.mem_singleton_self s
    have hKD : ∀ t, K.get t ⊆ D := KMap.get_subset (ghost_supports_iff.1 hI₀.known.state).1
    cases hmove with
    | @mk _ _ σ' _ x' B N l z hF hmG hmv hfit' hd =>
      obtain ⟨b'', K'', q'⟩ := x'
      obtain ⟨hmE, hK'', hb''⟩ : E.move q B N l acc q' ∧ K'' = K ∧
          b'' = if acc = true then none else b := hmG
      obtain rfl : K = K'' := hK''.symm
      subst hb''
      have hF₁ : FitsAt sem σ₁ g₁ z := hsp.fitsAt_left hside hF
      have hmv' : Move sem σ (E.part q) l σ' (E.part q') := hmv
      have hfit'' : Fits sem σ' (E.part q') := hfit'
      have hB : Disjoint B D := hd.mono_right Finset.subset_union_left
      have hBN : B ⊆ N := hI₀.env.known _ _ _ _ _ _ hmE
      have hUD' : U ∪ B ⊆ D ∪ N ∪ supp z.1 := Finset.union_subset
        (hUD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (hBN.trans (Finset.subset_union_right.trans Finset.subset_union_left))
      have hKsU' : K.get s ∩ (U ∪ B) ⊆ D₀ := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
        rcases Finset.mem_union.1 hx2 with hx2 | hx2
        · exact hKsU (Finset.mem_inter.2 ⟨hx1, hx2⟩)
        · exact (Finset.disjoint_left.1 hB hx2 (hKD s hx1)).elim
      rcases hmv'.split_env hfit'' hsp hside with
        ⟨σ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨t, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
      · obtain ⟨z', hF'⟩ := hfit''
        have hmES : SlMove M sem E F (b, K₂, σ₂, g₁, q) B N l acc
            (if acc = true then none else b, K₂, σ₂, g₁', q') :=
          SlMove.env (BsEnv.env hmE hnew hmv'.ok hside')
        have hmove₁ : (sys M sem (E.sloppy M sem F)).move
            (D, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) acc
            (D ∪ N ∪ supp z.1, σ₁',
              ((if acc = true then none else b, K₂, σ₂, g₁', q') : (E.sloppy M sem F).Q)) :=
          EMove.mk (part := (E.sloppy M sem F).part)
            (mv := fun x B N l x' => (E.sloppy M sem F).move x B N l acc x')
            (q := ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q))
            (q' := ((if acc = true then none else b, K₂, σ₂, g₁', q') : (E.sloppy M sem F).Q))
            hF₁ hmES hmv₁ ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd
        refine ⟨_, Or.inl hmove₁, UCore.mk (U := U ∪ B) (k := k) hsp' hside' hI' ?_
          (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hkle ?_
          (hD₀U.trans Finset.subset_union_left) hUD' ?_ hKsU'⟩
        · rw [hmv₁.pool_eq]
          exact h1
        · intro c' p' hcp
          rw [hmv₁.pool_eq] at hcp
          rw [Cfg.stopPost_congr (hmv₁.tok_of hF₁.out hss)]
          exact hsafe c' p' hcp
        · exact Known.made hKU hmES (hmv₁.setThr hss ⊥ (emp, k))
      · have hmES : SlMove M sem E F (b, K₂, σ₂, g₁, q) B N .quiet acc
            (if acc = true then none else b, K₂, (σ₂.dropOut t).dropTok t, g₁, q') :=
          SlMove.env (BsEnv.take hmE ho₂ hr hj hside')
        have hmove₁ : (sys M sem (E.sloppy M sem F)).move
            (D, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) acc
            (D ∪ N ∪ supp z.1, σ₁,
              ((if acc = true then none else b, K₂, (σ₂.dropOut t).dropTok t, g₁, q') :
                (E.sloppy M sem F).Q)) :=
          EMove.mk (part := (E.sloppy M sem F).part)
            (mv := fun x B N l x' => (E.sloppy M sem F).move x B N l acc x')
            (q := ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q))
            (q' := ((if acc = true then none else b, K₂, (σ₂.dropOut t).dropTok t, g₁, q') :
              (E.sloppy M sem F).Q))
            hF₁ hmES (Move.quiet rfl) ⟨z, hF₁⟩ hd
        refine ⟨_, Or.inl hmove₁, UCore.mk (U := U ∪ B) (k := k) hsp' hside' hI' h1 ?_ hkle hsafe
          (hD₀U.trans Finset.subset_union_left) hUD' ?_ hKsU'⟩
        · exact (Finset.union_subset_union (Finset.Subset.refl _)
            (Finset.erase_subset _ _)).trans
            (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        · exact Known.made (sem := sem) hKU hmES (Move.quiet rfl)

theorem proof_split_until (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (s : 𝔸) (D₀ : Finset 𝔸) :
    Sys.Until (gsys M sem E F) (segMark M sem E F s)
      (fun u v => UCore M sem E F s D₀ u v ∧ ¬ v.2.1.AtEnd s)
      (fun u v => UCore M sem E F s D₀ u v ∧ v.2.1.AtEnd s) where
  step u v u' _ hs := hs.elim
  bot u v _ hb := hb.elim
  move := by
    rintro ⟨D, σ, b, K, q⟩ v acc u' ⟨hC, hne⟩ hmove
    have fin : ∀ v', (segMark M sem E F s).move v acc v' → UCore M sem E F s D₀ u' v' →
        ∃ b' v', (segMark M sem E F s).move v b' v' ∧ (acc = true → b' = true) ∧
          ((UCore M sem E F s D₀ u' v' ∧ ¬ v'.2.1.AtEnd s) ∨
            (UCore M sem E F s D₀ u' v' ∧ v'.2.1.AtEnd s)) := fun v' hm h => by
      by_cases he : v'.2.1.AtEnd s
      · exact ⟨acc, v', hm, id, Or.inr ⟨h, he⟩⟩
      · exact ⟨acc, v', hm, id, Or.inl ⟨h, he⟩⟩
    have hI₀ : GInv M sem E (D, σ, (b, K, q)) := by
      cases hC with
      | mk _ _ h _ _ _ _ _ _ _ _ => exact h
    have hI' := hI₀.move hW hmove
    rcases hmove with hthr | henv
    · cases hthr with
      | @mk _ _ σ₀ σ' _ b' _ _ t B N z _ hx hF hst hd hbud hacc =>
        by_cases hts : s = t
        · subst hts
          have hnat : ¬ AtThr σ s := fun h => by
            cases hC with
            | mk hsp _ _ h1 _ _ _ _ _ _ _ =>
              obtain ⟨c, p, hc, hthr⟩ := h
              rcases hsp.pool.cases hc with ⟨h₁, -⟩ | ⟨h₂, -⟩
              · exact hne (AtThr.proof_atEnd ⟨c, p, h₁, hthr⟩)
              · have hs₁ : s ∈ _ := h1.symm ▸ Finset.mem_singleton_self s
                obtain ⟨cp, hcp⟩ := FMap.mem_dom_iff.1 hs₁
                rw [hsp.pool.right_none hcp] at h₂
                cases h₂
          obtain rfl : σ = σ₀ := by
            cases hx with
            | same => rfl
            | swap ht hthr _ _ => exact (hnat ⟨_, _, ht, hthr⟩).elim
          obtain rfl : b = b' := (hbud.eq_of_not fun h => hnat h.1).symm
          obtain ⟨v', hm, hC'⟩ := hC.proof_front hW hM hI hne hF hst hd hacc hI'
          exact fin v' hm hC'
        · obtain ⟨v', hm, hC'⟩ := hC.proof_back hW hts hx hF hst hd hbud hacc hI'
          exact fin v' hm hC'
      | @bot _ _ _ t p _ ht hacc => exact fin v (hC.proof_spin ht hacc) hC
    · obtain ⟨v', hm, hC'⟩ := hC.proof_env henv hI'
      exact fin v' hm hC'

end Rel

end Pool

end SSA
