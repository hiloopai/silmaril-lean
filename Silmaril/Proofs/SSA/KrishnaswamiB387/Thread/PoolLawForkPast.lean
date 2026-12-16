module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkPast.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Nom.FinPerm

variable {𝔸 : Type*} [DecidableEq 𝔸]

theorem proof_map_swap_of_mem {a b : 𝔸} {s : Finset 𝔸} (ha : a ∈ s) (hb : b ∈ s) :
    s.map (swap a b).toEmbedding = s := by
  have key : ∀ c, c ∈ s → swap a b c ∈ s := fun c hc => by
    by_cases h1 : c = a
    · rw [h1, swap_apply_left]
      exact hb
    · by_cases h2 : c = b
      · rw [h2, swap_apply_right]
        exact ha
      · rw [swap_apply_of_ne_of_ne h1 h2]
        exact hc
  have inv : ∀ c, swap a b (swap a b c) = c := fun c => by
    have h : (swap a b)⁻¹ (swap a b c) = c := inv_apply_self _ _
    rwa [swap_inv] at h
  ext c
  constructor
  · intro hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hc
    exact key x hx
  · intro hc
    exact Finset.mem_map.2 ⟨swap a b c, key c hc, inv c⟩

end Nom.FinPerm

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Run

variable [MulAction (FinPerm 𝔸) E.Q] {a t : 𝔸} {Q : Fml} {px : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

theorem Known.proof_one_tree {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q}
    (hK : Known E D (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hc : Supports (↑D : Set 𝔸) c') :
    Known E D (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q := by
  obtain ⟨h1, -, h3, h4, h5⟩ := Cfg.supports_iff.1 hK.pool
  obtain ⟨ht, -, hp⟩ := Cfg.supports_thr hK.pool
    (show (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).pool.val t = some (c, p)
      from FMap.val_single_self _ _)
  exact ⟨hK.env, Cfg.supports_iff.2 ⟨h1,
    FMap.supports_single (Finset.mem_coe.2 ht) (supports_pair hc (supports_iff_supp.2 hp)),
    h3, h4, h5⟩, hK.state⟩

theorem FJThr.proof_trun_par_down (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : Tree (thrSigF 𝔸 Fml S).R Zd}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zd} (h : TRun M sem E t k' x u y u') :
    ∀ {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸} {pp pp' ps : Part 𝔸 W Fml},
      FJThr a t Q (x.bind k) (x.bind k') ca pp pp' px ps σ u.2.1 → Known E D σ u.2.2 →
      a ∉ D → D ⊆ u.1 → a ∈ u.1 →
      ∃ (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (pp₁ pp₁' ps₁ : Part 𝔸 W Fml),
        TRun M sem E t k x (D, σ, u.2.2) y (D₁, σ₁, u.2.2) ∧ u'.2.2 = u.2.2 ∧
        FJThr a t Q (k y) (k' y) ca pp₁ pp₁' px ps₁ σ₁ u'.2.1 ∧ Known E D₁ σ₁ u.2.2 ∧
        a ∉ D₁ ∧ D₁ ⊆ u'.1 := by
  induction h with
  | ret y u =>
    intro σ D pp pp' ps hM hK haD hD _
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    exact ⟨D, σ, pp, pp', ps, TRun.ret y _, rfl, hM, hK, haD, hD⟩
  | @step Dτ τ q z' k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro σ D pp pp' ps hM hK haD hD haτ
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k)
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') ca pp pp' px ps σ τ := hM
    have hK' : Known E D σ q := hK
    have hD' : D ⊆ Dτ := hD
    have haτ' : a ∈ Dτ := haτ
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_t))
    obtain ⟨z, hFσ, ez, -, -⟩ := hM'.fits_down hF
    obtain ⟨eσ, heσ, hpeσ⟩ := Cfg.take_thr hFσ.prod hM'.thr_s
    have hpp : p.1 = pp.1 := join_func hM'.hd.1 (join_emp pp.1)
    have h1 : Join pp.1 e.1 z.1 := by rw [ez, ← hpp]; exact hpe.1
    obtain ⟨f, hf, hpf⟩ := join_assoc (join_comm hM'.split.1) hpeσ.1
    obtain rfl : f = e.1 := join_cancel (join_comm hpf) (join_comm h1)
    obtain ⟨hσ, hhσ, hj₂⟩ := join_assoc' hj' hf
    have hact' : M.ActStep ⟨k₀, v₀⟩ z.1 B b w' := by rw [ez]; exact hact
    have hdσ : Disjoint B (D ∪ supp z.1) := by
      rw [ez]
      exact hd.mono_right (Finset.union_subset_union_left hD')
    have hzD : supp z.1 ⊆ D := hK'.whole_sub hsem hFσ
    have hts : σ.pool.val t = some (Tree.node ⟨.inl k₀, v₀⟩ (fun b => (κ b).bind k), ps) := by
      rw [← Tree.bind_node]
      exact hM'.thr_s
    have hvD : supp v₀ ⊆ D := supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S)
      (k := Sum.inl k₀) (v := v₀) (Tree.supports_node_act (Cfg.supports_thr hK'.pool hts).2.1))
    have haB : a ∉ B := fun hb => Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ haτ')
    have hout : a ∉ supp (b, w') := by
      obtain ⟨O, hO, hmem, -, -⟩ := hact'
      have h2 := hI _ _ _ hO _ hmem
      rw [Res.supp_mk, ActSig.supp_act] at h2
      intro ha
      rcases Finset.mem_union.1 (h2 (Finset.mem_sdiff.2 ⟨ha, haB⟩)) with h | h
      · exact haD (hvD h)
      · exact haD (hzD h)
    have hstepσ := Step.base (M := M) (sem := sem) hts heσ hpeσ hact' hj₂
    have hK₂ := Known.step hW (s := (D, σ, q)) hK' (EStep.mk hFσ hstepσ hdσ)
    have hM₂ : FJThr a t Q ((κ b).bind k) ((κ b).bind k') ca (h', pp.2) (h', p.2) px
        (hσ, ps.2) (σ.setThr t ((κ b).bind k) (hσ, ps.2))
        (τ.setThr t ((κ b).bind k') (h', p.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right_t _ _, FMap.val_insert_self _ _ _,
        FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne _).trans hM'.thr_a,
        ⟨join_comm hhσ, hM'.split.2⟩, ⟨join_emp h', hM'.hd.2⟩, hM'.ne⟩
    obtain ⟨D₁, σ₁, pp₁, pp₁', ps₁, hrun, eq, hM₁, hK₁, ha₁, hD₁⟩ := ih hM₂ hK₂
      (show a ∉ D ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1 by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨haD, fun h => haD (hzD h), hout⟩, fun h => haD (hzD h)⟩)
      (show D ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1 ⊆
          Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [ez]
        exact names_step_sub hD')
      (Finset.mem_union_left _ (Finset.mem_union_left _ haτ'))
    exact ⟨D₁, σ₁, pp₁, pp₁', ps₁, TRun.step hFσ hM'.thr_s heσ hpeσ hact' hj₂ hdσ hrun, eq,
      hM₁, hK₁, ha₁, hD₁⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem FJThr.proof_trun_par_up {x : Tree (thrSigF 𝔸 Fml S).R Zd}
    {Qr : Set (X × Part 𝔸 W Fml)} {Sp : Set (Part 𝔸 W Fml)}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zd} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {pp pp' ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) (x.bind k') ca pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) →
      M.SafeDRev sem (fun _ => Qr) (fun _ => Sp) Dτ (x.bind k') pp' →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) (k' y) ca pp₁ pp₁' px ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) ∧
        M.SafeDRev sem (fun _ => Qr) (fun _ => Sp) Dτ₁ (k' y) pp₁' := by
  induction h with
  | ret y u =>
    intro τ Dτ pp pp' ps _ hM hD hDτ hfit hsa
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    rw [Tree.ret_bind] at hsa
    exact ⟨Dτ, τ, pp, pp', ps, hD, hDτ, rfl, Sys.Reach.refl _, hM, hfit, hsa⟩
  | @step D σ q z k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro τ Dτ pp pp' ps haf hM hD hDτ hfit hsa
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k)
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') ca pp pp' px ps σ τ := hM
    have hD' : D ⊆ Dτ := hD
    have hDτ' : Dτ ⊆ insert a D := hDτ
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_s))
    obtain ⟨z', hFτ⟩ : Fits sem τ (E.part q) := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM'.fits_down hFτ
    obtain rfl : z₀ = z := hF₀.prod.func hF.prod
    obtain ⟨eτ, heτ, hpeτ⟩ := Cfg.take_thr hFτ.prod hM'.thr_t
    have hpp : pp'.1 = pp.1 := join_func hM'.hd.1 (join_emp pp.1)
    have h1 : Join pp.1 eτ.1 z₀.1 := by rw [ez, ← hpp]; exact hpeτ.1
    obtain ⟨f, hf, hpf⟩ := join_assoc (join_comm hM'.split.1) hpe.1
    obtain rfl : f = eτ.1 := join_cancel (join_comm hpf) (join_comm h1)
    have hBn : B ⊆ u'.1 := by
      obtain ⟨O, -, -, hBs, -⟩ := hact
      refine (hBs.trans ?_).trans hrest.names
      exact Finset.subset_union_right.trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
    have haB : a ∉ B := fun hb => haf (hBn hb)
    have hdτ : Disjoint B (Dτ ∪ supp z'.1) := by
      rw [← ez]
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      rcases Finset.mem_union.1 hx' with h2 | h2
      · rcases Finset.mem_insert.1 (hDτ' h2) with rfl | h3
        · exact haB hx
        · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_left _ h3)
      · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_right _ h2)
    have hact' : M.ActStep ⟨k₀, v₀⟩ z'.1 B b w' := by rw [← ez]; exact hact
    obtain ⟨h₂, hh₂, hsa₂⟩ := (hsa.unfold.base k₀ v₀ (fun b => (κ b).bind k')
      (Tree.bind_node _ _ _) eτ.1 z'.1 hpeτ.1).2 B b w' hact'
      (hdτ.mono_right Finset.subset_union_left)
    obtain ⟨ab, hab, hab'⟩ := join_assoc' hh₂ hf
    obtain rfl : ab = h' := join_cancel hab' hj'
    have htt : τ.pool.val t = some (Tree.node ⟨.inl k₀, v₀⟩ (fun b => (κ b).bind k'), pp') := by
      rw [← Tree.bind_node]
      exact hM'.thr_t
    have step1 := Step.base (M := M) (sem := sem) htt heτ hpeτ hact' hh₂
    have e1 := EStep.mk (D := Dτ) hFτ step1 hdτ
    have hM₂ : FJThr a t Q ((κ b).bind k) ((κ b).bind k') ca (h₂, pp.2) (h₂, pp'.2) px
        (ab, p.2) (σ.setThr t ((κ b).bind k) (ab, p.2))
        (τ.setThr t ((κ b).bind k') (h₂, pp'.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right_t _ _, FMap.val_insert_self _ _ _,
        FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne _).trans hM'.thr_a,
        ⟨join_comm hab, hM'.split.2⟩, ⟨join_emp h₂, hM'.hd.2⟩, hM'.ne⟩
    obtain ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, eq, hreach, hM₁, hfit₁, hsa₁⟩ := ih haf hM₂
      (show D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1 ⊆
          Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [← ez]
        exact names_step_sub hD')
      (show Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 ⊆
          insert a (D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1) by
        rw [← ez, ← Finset.insert_union, ← Finset.insert_union]
        exact names_step_sub hDτ')
      (step1.fits ⟨z', hFτ⟩)
      (hsa₂.weaken (names_safe_sub _ _ _) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    exact ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, eq, (Sys.Reach.step e1).trans hreach, hM₁, hfit₁,
      hsa₁⟩

end Run

section Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} {G : Finset 𝔸}

theorem LkRel.proof_same {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LkRel M sem E G t P Q κ u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | mk hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
    exact ⟨rfl, fun he => (Finset.notMem_empty t
      (Eq.mp (congrArg (t ∈ ·) he) (FMap.mem_dom_of_eq_some hM.thr_s))).elim⟩

theorem proof_lk_lead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) :
    (sys M sem E).Lead (sys M sem E) (LkRel M sem E G t P Q κ) (ShLeB387 M sem E G) where
  step u v u' hR hstep := by
    cases hR with
    | @mk D D' D₀ σ τ q a pp pp' pc ps hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) (hK.mono hD₀) hstep
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := hone s hs.mem_pool
        obtain ⟨pc₁, pp₁, pp₁', z₀, b, T', rfl, rfl, hPr, -, -, -, -, -, -, -, -⟩ :=
          hs.fork_inv hM.thr_s
        have haD : a ∈ D := hD' haD'
        have hbD : b ∉ D := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self b)
          (Finset.mem_union_left _ h)
        obtain ⟨π, hπ⟩ : ∃ π : FinPerm 𝔸, π = FinPerm.swap a b := ⟨_, rfl⟩
        have hπb : π b = a := by rw [hπ]; exact FinPerm.swap_apply_right a b
        have hfix : ∀ c ∈ D₀, π c = c := fun c hc => by
          rw [hπ]
          exact FinPerm.swap_apply_of_ne_of_ne (fun e => haD₀ (e ▸ hc))
            (fun e => hbD (hD₀ (e ▸ hc)))
        have eq : π • q = q := hK.state π fun c hc => hfix c (Finset.mem_coe.1 hc)
        have eσ : π • σ = σ := hK.pool π fun c hc => hfix c (Finset.mem_coe.1 hc)
        have et : π s = s := hfix s (Cfg.supports_thr hK.pool hM.thr_s).1
        have eg : π • E.part q = E.part q := by
          rw [← hN.part π (fun c hc => hfix c (hG hc)) q, eq]
        have hs' : Step M sem σ (E.part q) s {a} {a} (π • σ₁) := by
          have h1 := hs.smul hE hsem π
          rw [eσ, eg, et, Finset.map_singleton] at h1
          exact hπb ▸ h1
        obtain ⟨pc₂, pp₂, pp₂', z₂, a₂, T₂, eB, -, -, hpc₂, hjc₂, -, -, hact₂, -, -, eσ'⟩ :=
          hs'.fork_inv hM.thr_s
        obtain rfl : a = a₂ := Finset.singleton_injective eB
        obtain ⟨-, hjb₂, rfl⟩ := hact₂.fork_inv
        obtain rfl : pc₂ = pc := hPr ps pc₂ pc hpc₂ hpc ⟨pp₂, join_comm hjc₂⟩
          ⟨pp, join_comm hM.split⟩
        obtain rfl : pp₂ = pp := join_cancel (join_comm hjc₂) (join_comm hM.split)
        obtain rfl : pp₂' = pp' := join_func hjb₂ hM.hd
        have eτ : π • σ₁ = τ := eσ'.trans hM.eq.symm
        have hDu : D ⊆ D ∪ {b} ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have emap : (D ∪ {b} ∪ supp z.1).map π.toEmbedding = D ∪ {b} ∪ supp z.1 := by
          rw [hπ]
          exact FinPerm.proof_map_swap_of_mem (hDu haD) (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
        have h := ShLeB387.rename (M := M) hW hE hsem hN hK' ((hG.trans hD₀).trans hDu) (π := π)
          (fun c hc => hfix c (hG hc)) ∅
        rw [eq, eτ, Finset.union_empty, emap] at h
        exact h.fewer (hD'.trans hDu)
  move u v acc u' hR hmove := by
    cases hR with
    | @mk D D' D₀ σ τ q a pp pp' pc ps hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have haD : a ∈ D := hD' haD'
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hmade : a ∉ l.made := fun h' => haB (hN.fresh _ _ _ _ _ _ hmE h')
        obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hF hF₂.prod haz hmade)
        obtain ⟨hq', hl⟩ := hK.env.made D₀ q B N l acc q' (Finset.Subset.refl _) hK.state hmE
        have hsub : D₀ ∪ B ∪ l.given ⊆ D₀ ∪ B :=
          Finset.union_subset (Finset.Subset.refl _)
            ((hmv.given_subset hK.pool).trans Finset.subset_union_left)
        have hK₁ : Known E (D₀ ∪ B) σ₁ q' :=
          ⟨hK.env.mono Finset.subset_union_left,
            hmv.supports (hK.pool.mono (Finset.coe_subset.2 Finset.subset_union_left))
              ((MvLbl.supports_iff.1 hl).trans hsub),
            hq'.mono (Finset.coe_subset.2 hsub)⟩
        have hpool : σ₁.pool = σ.pool := by cases hmv <;> rfl
        have hBN : B ⊆ N := hK.env.known _ _ _ _ _ _ hmE
        refine ⟨acc, _, EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD')), id,
          LkRel.mk (D₀ := D₀ ∪ B) ?_
            (Finset.mem_union_left _ (Finset.mem_union_left _ haD'))
            (hG.trans Finset.subset_union_left)
            (Finset.union_subset (hD₀.trans (Finset.subset_union_left.trans
              Finset.subset_union_left)) (hBN.trans (Finset.subset_union_right.trans
              Finset.subset_union_left)))
            (fun h => (Finset.mem_union.1 h).elim haD₀ haB) hK₁
            (fun s hs => hone s (hpool ▸ hs)) hpc hM' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact names_step_sub hD'
  bot u v hR hb := by
    cases hR with
    | @mk D D' D₀ σ τ q a pp pp' pc ps hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
      obtain ⟨s, p₁, hs⟩ := hb
      obtain rfl := hone s (FMap.mem_dom_of_eq_some hs)
      exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1.symm

theorem proof_fork_late (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LkRel M sem E G t P Q κ u v) : ShLeB387 M sem E G u v :=
  ShLeB387.of_lead (proof_lk_lead hW hE hsem hN) (fun _ _ h => h.proof_same) (fun _ _ h => h) h

end Late

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_fork_past_switch [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : GoodRev M sem D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p),
      tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    ShLeB387 M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have hG' := EStep.goodRev (s := (D, _, q)) hstep hG
  cases hstep with
  | @mk _ _ σ₁ _ s B N z hF hs hdis =>
    obtain rfl : s = t := one_thr_eq hs.mem_pool
    obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, hPr, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
      hs.fork_inv (FMap.val_single_self _ _)
    obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
    obtain rfl := hz₀.func hF.prod
    have hbt : b ≠ s := fun e => hbp (by
      rw [e]
      exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
    have htk : tk.val b = none := by
      cases htk : tk.val b with
      | none => rfl
      | some Q' =>
        obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
          (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
        rw [Cfg.part_tok_of htk] at hr₁
        exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
    have hM : FJThr b s Q (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
        (Tree.bind d (r b)) cc pp pp' pc p
        (⟨T, FMap.single s (Tree.bind d fun x =>
          Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) _ :=
      FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) hbt hbT htk
        (FMap.not_mem_dom_iff.1 hbo) hjc hjb
    obtain ⟨lvl, Qd, Sd, m, O, hsafe⟩ := htot pc pp hpc hjc
    have hbD : b ∉ D := fun h => Finset.disjoint_left.1 hdis (Finset.mem_singleton_self b)
      (Finset.mem_union_left _ h)
    have hDτ : D ⊆ D ∪ {b} ∪ supp z₀.1 :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hbDτ : b ∈ D ∪ {b} ∪ supp z₀.1 :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b))
    have hKR := hK.proof_one_tree (c' := Tree.bind d fun x =>
      Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (hs'.supports.mono (Finset.coe_subset.2 (hD₀.trans hD)))
    refine ShLeB387.of_runsFirst (local_first hW hE hI hP hsem trivial
      (Machine.SafeDTotRev.frame hsafe hjb) hloc (r b) ((hD₀.trans hD).trans hDτ) hK' hG'
      hM.thr_t) (hGD.trans hDτ) fun D₁ y p' hrun => ?_
    obtain ⟨Dr, σr, pp₁, pp₁', ps₁, hrunσ, -, hM₁, hK₁, hb₁, hDr⟩ :=
      hM.proof_trun_par_down hW hI hsem hrun hKR hbD hDτ hbDτ
    obtain ⟨z', hFτ⟩ := (GoodRev.reach hrun.srun.reach hG').fits
    obtain ⟨z₁, hFσ, -, -, hbz₁⟩ := hM₁.fits_down hFτ
    have step2 := Step.fork (M := M) (sem := sem) (g := E.part q) hM₁.thr_s hPr hpc hM₁.split
      (FMap.not_mem_dom_iff.2 hM₁.fj.no_a) (FMap.not_mem_dom_iff.2 hM₁.fj.no_out)
      (TAct.fork b Q hM₁.fj.na hM₁.hd) hFσ.prod hbz₁
    have hz₁ : supp z₁.1 ⊆ Dr := hK₁.whole_sub hsem hFσ
    have e2 := EStep.mk (D := Dr) hFσ step2
      (Finset.disjoint_singleton_left.2 fun h =>
        (Finset.mem_union.1 h).elim hb₁ fun h => hb₁ (hz₁ h))
    have hsub : Dr ∪ {b} ∪ supp z₁.1 ⊆ D₁ :=
      Finset.union_subset (Finset.union_subset hDr
        (Finset.singleton_subset_iff.2 (hrun.names hbDτ))) (hz₁.trans hDr)
    refine (ShLeB387.of_reach (hrunσ.srun.reach.trans (Sys.Reach.step e2)) ?_).fewer hD
    have key : ∀ τ' τ'' : Cfg 𝔸 S W Fml X, τ'' = τ' →
        ShLeB387 M sem E G (D₁, τ'', q) (Dr ∪ {b} ∪ supp z₁.1, τ', q) := fun τ' τ'' e =>
      e ▸ (ShLeB387.refl G _).fewer hsub
    exact key _ _ hM₁.eq

theorem LeSRev.proof_fork_past [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p := by
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known
    (c := Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  exact ShLeB387.poolLe hE hsem (ShLeB387.of_lead
    (oneLd_lead (D₀ := D₁) (Sw := ShLeB387 M sem E D₁) fun hD' hD₀ hK hG hstep =>
      proof_fork_past_switch hW hE hI hP hsem hloc htot hs' hD' (hD.trans hD₀) (hD₀.trans hD')
        hK hG hstep)
    (fun _ _ h => h.same) (fun _ _ h => h)
    (OneLd.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hKL
      (good_one_of_safeDRev hs hD hSp hF))) hKR

theorem LeSRev.proof_past_fork [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeSRev M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p := by
  refine ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known
    (c := Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  obtain ⟨z, hFz⟩ := (fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))).1 hF
  obtain ⟨hPr, pc, pp, hpc, hsplit, hch⟩ := hs.unfold.fork P Q _ rfl
  obtain ⟨lvl, Qd, Sd, m, O, hsafe⟩ := htot pc pp hpc hsplit
  have hz1 : supp z.1 ⊆ D₁ := hKL.whole_sub hsem hFz
  refine ShLeB387.poolLe hE hsem (ShLeB387.of_runsFirst (local_first hW hE hI hP hsem trivial
    (Machine.SafeDTotRev.frame hsafe (join_comm hsplit)) hloc
    (fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) hD hKR
    (good_one_of_safeDRev hs' hD hSp hF) (FMap.val_single_self _ _)) (Finset.Subset.refl D₁)
    fun D₂ y p' hrun => ?_) hKL
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  have hD₁₂ : D₁ ⊆ D₂ := hrun.names
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₂ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD₂, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have haD : a ∉ D₁ := fun h => haD₂ (hD₁₂ h)
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p) :=
    FMap.val_single_self _ _
  obtain ⟨e₀, -, hpe⟩ := hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
  rw [Cfg.part_thr_of ht₀] at hpe
  have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
    (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe)) (FMap.not_mem_dom_iff.1 hah))
  obtain ⟨pp', hpp'⟩ : ∃ pp', Join pp (hdl W a Q) pp' := ⟨_, join_hdl_of_not_mem Q hpa⟩
  have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) ht₀ hPr hpc hsplit
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.2 (by simp [hat]))
    (show a ∉ (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).dom by simp)
    (TAct.fork a Q hTa hpp') hFz.prod har
  have e1 := EStep.mk (D := D₁) hFz step1
    (Finset.disjoint_singleton_left.2 fun h => (Finset.mem_union.1 h).elim haD haz1)
  have hDτ : D₁ ⊆ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have haDτ : a ∈ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hDτ' : D₁ ∪ {a} ∪ supp z.1 ⊆ insert a D₁ := by
    intro b hb
    simp only [Finset.mem_union, Finset.mem_singleton] at hb
    rcases hb with (h1 | h1) | h1
    · exact Finset.mem_insert_of_mem h1
    · exact h1 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hz1 h1)
  have hM : FJThr a t Q (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.bind d (r a)) cc pp pp' pc p
      (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) _ :=
    FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) hat hTa
      (tokOne_val_of_ne hat o) rfl hsplit hpp'
  have hcha := hch a fun h => haD (hD h)
  obtain ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, -, hreach, hM₁, hfit₁, -⟩ := hM.proof_trun_par_up hrun
    haD₂ hDτ hDτ' (step1.fits ⟨z, hFz⟩)
    ((hcha.2 pp' hpp').weaken (Finset.insert_subset haDτ (hD.trans hDτ))
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
  have hreach' : (sys M sem E).Reach
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q) (Dτ₁, τ₁, q) :=
    (Sys.Reach.step e1).trans hreach
  have haτ₁ : a ∈ Dτ₁ := names_of_reach hreach haDτ
  have hone : ∀ s ∈ ((Cfg.one T t (Tree.bind d fun x =>
      Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o : Cfg 𝔸 S W Fml X).setThr t
        (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r y)) p').pool.dom, s = t := fun s hs => by
    rcases Finset.mem_insert.1 hs with h | h
    · exact h
    · exact Finset.mem_singleton.1 h
  exact ShLeB387.of_reach hreach' ((ShLeB387.more hW hE hsem hK₂ hD₁₂ h3).trans
    (proof_fork_late hW hE hsem hSt.env (LkRel.mk (Finset.Subset.refl Dτ₁) haτ₁ hD₁₂ h3 haD₂ hK₂
      hone hpc hM₁ hfit₁)))

end Law

end Pool

end SSA
