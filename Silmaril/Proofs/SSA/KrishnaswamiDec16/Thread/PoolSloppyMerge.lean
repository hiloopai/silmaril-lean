module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyMerge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyMerge.lean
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

omit [Infinite 𝔸] in
theorem proof_not_isThr_node {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X} :
    ¬ IsThr (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) := by
  rintro ⟨k', v', κ', h⟩
  have h2 := congrArg Tree.cut h
  rw [Tree.cut_node, Tree.cut_thr] at h2
  exact Tree.ret_ne_node _ _ _ h2.symm

theorem Exch.proof_out_eq {K : KMap 𝔸} {t : 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ σ₀) :
    σ₀.out = σ.out := by
  cases hx <;> rfl

section Rel

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {s t : 𝔸} {D₁ B N : Finset 𝔸} {σ₁ σ₁' σ₂ : Cfg 𝔸 S W Fml X} {b b' : Option ℕ}
  {K₂ : KMap 𝔸} {g₁ : Part 𝔸 W Fml} {q : E.Q}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool} {z : Part 𝔸 W Fml}

theorem SRel.proof_mono {D₁' : Finset 𝔸}
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    (hD : D₁ ⊆ D₁') :
    SRel M sem E F s (D₁', σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u := by
  cases hR with
  | mk hsp hside hG h1 hsub hids hkle hInv =>
    exact SRel.mk hsp hside hG h1 (hsub.trans hD) (hids.trans hD) hkle hInv

theorem SRel.proof_split
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u) :
    Split u.2.1 σ₁ σ₂ ∧ u.2.2.2.2 = q := by
  cases hR with
  | mk hsp _ _ _ _ _ _ _ => exact ⟨hsp, rfl⟩

theorem SRel.proof_front (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    {k₀ : S.Kind} {v₀ : S.Arg k₀} {κ₀ : S.Ret k₀ → Tree (thrSigF 𝔸 Fml S).R X}
    {ps : Part 𝔸 W Fml}
    (hcs : σ₁.pool.val s = some (Tree.node (⟨.inl k₀, v₀⟩ : (thrSigF 𝔸 Fml S).Act) κ₀, ps))
    (hF₁ : FitsAt sem σ₁ g₁ z) (hst : Step M sem σ₁ g₁ s B N σ₁')
    (hd : Disjoint B (D₁ ∪ supp z.1)) (hacc : acc = true → F q) :
    ∃ u', (gsys M sem E F).move u acc u' ∧
      SRel M sem E F s
        (D₁ ∪ N ∪ supp z.1, σ₁', ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u' := by
  cases hR with
  | @mk D _ σ _ _ _ _ _ K _ hsp hside hG h1 hsub hids hkle hInv =>
    obtain ⟨z₀, hF₀⟩ := hG.good.fits
    have hF : FitsAt sem σ (E.part q) z := hsp.fitsAt_of_left hside hF₀.out hF₁
    obtain ⟨σ', hs', hsp'⟩ := hst.merge_left hsp hside hF
      (hd.mono_right (hids.trans Finset.subset_union_left))
    have hnat : ¬ (AtThr σ s ∧ ¬ F q) := by
      rintro ⟨⟨c, p, hc, hthr⟩, -⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((hsp.pool.left hcs).symm.trans hc))
      exact proof_not_isThr_node hthr
    have hmove : (gsys M sem E F).move (D, σ, (b, K, q)) acc
        (D ∪ N ∪ supp z.1, σ', (b, K.add s B, q)) :=
      Or.inl (GThr.mk Exch.same hF hs'
        (hd.mono_right (Finset.union_subset_union_left hsub)) (BudStep.free hnat) hacc)
    have hKD : K.get s ⊆ D := KMap.get_subset (ghost_supports_iff.1 hG.known.state).1 s
    obtain ⟨e, z', b₀, w', h', -, hj, hact, hj', -, rfl⟩ := hst.base_inv hcs
    obtain ⟨hsafe₀, hps⟩ := hInv _ ps hcs
    have hBK : Disjoint B (K.get s) :=
      hd.mono_right ((hKD.trans hsub).trans Finset.subset_union_left)
    obtain ⟨hsf, hsup⟩ := safeD_base_local hW hM hI (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ _ => Set.Subset.rfl) hsafe₀ hps hj.1 hact hj' hBK
    refine ⟨_, hmove, SRel.mk hsp' hside (hG.move hW hmove) ?_
      (Finset.union_subset_union_left (Finset.union_subset_union_left hsub))
      (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)) ?_ ?_⟩
    · show (σ₁.pool.insert s _).dom = {s}
      rw [FMap.dom_insert, h1, Finset.insert_eq_of_mem (Finset.mem_singleton_self s)]
    · intro t ht
      rw [KMap.get_add_of_ne K ht]
      exact hkle t ht
    · intro c p hcp
      rw [show (σ₁.setThr s (κ₀ b₀) (h', ps.2)).pool.val s = some (κ₀ b₀, (h', ps.2))
        from FMap.val_insert_self _ _ _] at hcp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcp)
      rw [KMap.get_add_self]
      exact ⟨hsf, hsup⟩

theorem SRel.proof_back (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    {σ₀₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hF₁ : FitsAt sem σ₁ g₁ z) (hx₂ : Exch M sem K₂ t σ₂ σ₀₂)
    (hb : BStep M sem σ₀₂ t B N l σ₂') (hside' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁')
    (hbud : BudStep (AtThr σ₂ t ∧ ¬ F q) b b') (hacc : acc = true → F q)
    (hmv : Move sem σ₁ g₁ l σ₁' g₁') (hfit₁ : Fits sem σ₁' g₁')
    (hd : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ u', (gsys M sem E F).move u acc u' ∧
      SRel M sem E F s (D₁ ∪ N ∪ supp z.1, σ₁',
        ((b', K₂.add t B, σ₂', g₁', q) : (E.sloppy M sem F).Q)) u' := by
  cases hR with
  | @mk D _ σ _ _ _ _ _ K _ hsp hside hG h1 hsub hids hkle hInv =>
    have hss : s ∈ σ₁.pool.dom := by rw [h1]; exact Finset.mem_singleton_self s
    obtain ⟨cps, hcps⟩ := FMap.mem_dom_iff.1 hss
    have ht₂ : t ∈ σ₂.pool.dom := hx₂.pool_dom ▸ hb.mem_pool
    have hts : t ≠ s := fun e => by
      rw [e] at ht₂
      exact FMap.not_mem_dom_iff.2 (hsp.pool.right_none hcps) ht₂
    obtain ⟨σ₀, hx, hsp₀⟩ := hx₂.merge_right hsp ht₂ (hkle t hts)
    have hside₀ : BigJoin (σ₀₂.part (E.part q)) σ₀₂.slots g₁ := hx₂.side.2 hside
    obtain ⟨z₀, hF₀⟩ := hG.good.fits
    have hF₀' : FitsAt sem σ₀ (E.part q) z₀ := hx.fitsAt.2 hF₀
    have hF : FitsAt sem σ₀ (E.part q) z := hsp₀.fitsAt_of_left hside₀ hF₀'.out hF₁
    obtain ⟨σ', N', hs', hsp', hN'⟩ := hb.merge hW hM hside' hmv hfit₁ hsp₀ hside₀ hF
      (hd.mono_right Finset.subset_union_right)
    obtain ⟨cp₂, hcp₂⟩ := FMap.mem_dom_iff.1 ht₂
    have hbud' : BudStep (AtThr σ t ∧ ¬ F q) b b' :=
      hbud.congr (and_congr (atThr_congr (hcp₂.trans (hsp.pool.right hcp₂).symm)) Iff.rfl)
    have hmove : (gsys M sem E F).move (D, σ, (b, K, q)) acc
        (D ∪ N' ∪ supp z.1, σ', (b', K.add t B, q)) :=
      Or.inl (GThr.mk hx hF hs'
        (hd.mono_right (Finset.union_subset_union_left hsub)) hbud' hacc)
    refine ⟨_, hmove, SRel.mk hsp' hside' (hG.move hW hmove) ?_ ?_ ?_ ?_ ?_⟩
    · rw [hmv.pool_eq]
      exact h1
    · exact Finset.union_subset (Finset.union_subset
        (hsub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (hN'.trans (Finset.union_subset
          (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)))
        Finset.subset_union_right
    · intro a ha
      have h3 := hb.ids ha
      rw [hx₂.pool_dom, hx₂.proof_out_eq] at h3
      rcases Finset.mem_union.1 h3 with h3 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hids h3))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
    · intro t' ht'
      exact KMap.add_mono (hkle t' ht') t B
    · intro c p hcp
      rw [hmv.pool_eq] at hcp
      rw [Cfg.stopPost_congr (hmv.tok_of hF₁.out hss), KMap.get_add_of_ne K hts.symm]
      exact hInv c p hcp

theorem SRel.proof_env (hW : NomSepAlg.W1 𝔸 W)
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    {l : MvLbl 𝔸 W Fml X} {y : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q}
    (hF₁ : FitsAt sem σ₁ g₁ z) (hbe : BsEnv sem E (σ₂, g₁, q) B N l acc y)
    (hmv : Move sem σ₁ g₁ l σ₁' y.2.1) (hfit₁ : Fits sem σ₁' y.2.1)
    (hd : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ u', (gsys M sem E F).move u acc u' ∧
      SRel M sem E F s (D₁ ∪ N ∪ supp z.1, σ₁',
        ((if acc = true then none else b, K₂, y) : (E.sloppy M sem F).Q)) u' := by
  cases hR with
  | @mk D _ σ _ _ _ _ _ K _ hsp hside hG h1 hsub hids hkle hInv =>
    have hss : s ∈ σ₁.pool.dom := by rw [h1]; exact Finset.mem_singleton_self s
    obtain ⟨z₀, hF₀⟩ := hG.good.fits
    have hF : FitsAt sem σ (E.part q) z := hsp.fitsAt_of_left hside hF₀.out hF₁
    have hd' : Disjoint B (D ∪ supp z.1) :=
      hd.mono_right (Finset.union_subset_union_left hsub)
    have hsub' : D ∪ N ∪ supp z.1 ⊆ D₁ ∪ N ∪ supp z.1 :=
      Finset.union_subset_union_left (Finset.union_subset_union_left hsub)
    have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ ∪ N ∪ supp z.1 :=
      hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    cases hbe with
    | @env _ _ g₁' _ q' _ _ _ _ hmE hnew hok hside' =>
      have hmv₀ : Move sem σ₁ g₁ l σ₁' g₁' := hmv
      obtain ⟨σ', hmv', hsp'⟩ := hmv₀.merge_env hok hnew hsp hside hside'
      obtain ⟨z', hF₁'⟩ := hfit₁
      have hF₁'' : FitsAt sem σ₁' g₁' z' := hF₁'
      have hF' := hsp'.fitsAt_of_left hside' (hmv'.out_disj hF₀.out) hF₁''
      have hmove : (gsys M sem E F).move (D, σ, (b, K, q)) acc
          (D ∪ N ∪ supp z.1, σ', (if acc = true then none else b, K, q')) :=
        Or.inr (EMove.mk (part := E.ghost.part)
          (mv := fun x B N l x' => E.ghost.move x B N l acc x')
          (q := (b, K, q)) (q' := (if acc = true then none else b, K, q')) hF
          ⟨hmE, rfl, rfl⟩ hmv' ⟨z', hF'⟩ hd')
      refine ⟨_, hmove, SRel.mk hsp' hside' (hG.move hW hmove) ?_ hsub' hids' hkle ?_⟩
      · rw [hmv₀.pool_eq]
        exact h1
      · intro c p hcp
        rw [hmv₀.pool_eq] at hcp
        rw [Cfg.stopPost_congr (hmv₀.tok_of hF₁.out hss)]
        exact hInv c p hcp
    | @take _ _ _ q' _ _ _ t x r r' hmE ho₂ hr hj hside' =>
      have hmv₀ : Move sem σ₁ g₁ .quiet σ₁' g₁ := hmv
      obtain ⟨rfl, -⟩ := hmv₀.quiet_inv
      have htm₂ : t ∈ σ₂.out.dom := FMap.mem_dom_of_eq_some ho₂
      have hsp' := (hsp.dropOut_right (hsp.out.left_none ho₂)).dropTok_right
        (hsp.tokL t (Finset.mem_union_right _ htm₂))
      rw [hsp.tok_right_out htm₂] at hmE
      rw [hsp.tokPart_right_out htm₂] at hr
      obtain ⟨z', hF₁'⟩ := hfit₁
      have hF₁'' : FitsAt sem σ₁' g₁ z' := hF₁'
      have hF' := hsp'.fitsAt_of_left hside'
        (hF₀.out.mono_right (Finset.erase_subset _ _)) hF₁''
      have hmove : (gsys M sem E F).move (D, σ, (b, K, q)) acc
          (D ∪ N ∪ supp z.1, (σ.dropOut t).dropTok t,
            (if acc = true then none else b, K, q')) :=
        Or.inr (EMove.mk (part := E.ghost.part)
          (mv := fun x B N l x' => E.ghost.move x B N l acc x')
          (q := (b, K, q)) (q' := (if acc = true then none else b, K, q')) hF
          ⟨hmE, rfl, rfl⟩ (Move.cont (hsp.out.right ho₂) hr hj) ⟨z', hF'⟩ hd')
      refine ⟨_, hmove, SRel.mk hsp' hside' (hG.move hW hmove) h1 hsub' ?_ hkle hInv⟩
      exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
        hids'

theorem proof_merge_sloppy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (s : 𝔸) : Sys.Sim (segMark M sem E F s) (gsys M sem E F) (SRel M sem E F s) where
  step _ _ _ _ hs := hs.elim
  bot _ _ _ hb := hb.elim
  move := by
    rintro ⟨D₁, σ₁, b, K₂, σ₂, g₁, q⟩ u acc ⟨D₁', σ₁', x'⟩ hR hmove
    rcases hmove with hm | ⟨hst, hacc⟩ | ⟨hbot, e, hacc⟩
    · cases hm with
      | @mk _ _ _ _ _ B N l z hF₁ hmES hmv hfit₁ hd =>
        have hmES' : SlMove M sem E F (b, K₂, σ₂, g₁, q) B N l acc x' := hmES
        cases hmES' with
        | thr hx₂ hb hside' hbud hacc =>
          obtain ⟨u', hm', hR'⟩ := hR.proof_back hW hM hF₁ hx₂ hb hside' hbud hacc hmv hfit₁ hd
          exact ⟨acc, u', hm', id, hR'⟩
        | @bot _ _ _ _ _ t p _ ht hacc =>
          have hmv₀ : Move sem σ₁ g₁ .quiet σ₁' g₁ := hmv
          obtain ⟨rfl, -⟩ := hmv₀.quiet_inv
          obtain ⟨hsp, rfl⟩ := hR.proof_split
          exact ⟨acc, u, Or.inl (GThr.bot (hsp.pool.right ht) hacc), id,
            hR.proof_mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩
        | env hbe =>
          obtain ⟨u', hm', hR'⟩ := hR.proof_env hW hF₁ hbe hmv hfit₁ hd
          exact ⟨acc, u', hm', id, hR'⟩
    · obtain ⟨k₀, v₀, κ₀, ps, z, B, N, hcs, hF₁, hst', hd, hD', hx'⟩ := hst
      obtain rfl : D₁' = D₁ ∪ N ∪ supp z.1 := hD'
      obtain rfl : x' = ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q) := hx'
      obtain ⟨u', hm', hR'⟩ := hR.proof_front hW hM hI hcs hF₁ hst' hd hacc
      exact ⟨acc, u', hm', id, hR'⟩
    · obtain ⟨p, hp⟩ := hbot
      obtain ⟨rfl, rfl, rfl⟩ : D₁' = D₁ ∧ σ₁' = σ₁ ∧
          x' = ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q) := by
        simpa [Prod.ext_iff] using e
      obtain ⟨hsp, rfl⟩ := hR.proof_split
      exact ⟨acc, u, Or.inl (GThr.bot (hsp.pool.left hp) hacc), id, hR⟩

end Rel

end Pool

end SSA
