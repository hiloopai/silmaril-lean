module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyAbsorb.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyAbsorb.lean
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

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_carries_tree (s : 𝔸) (e e' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Carries (RTree (S := S) s e e' p) (· ≠ s) where
  tbl T h := ⟨by rw [h.1]; rfl, h.2⟩
  setThr c₁ p₁ h hs := ⟨by rw [h.1, Cfg.setThr_comm _ (Ne.symm hs)],
    (FMap.val_insert_of_ne _ (Ne.symm hs) _).trans h.2⟩
  dropThr h hs := ⟨by rw [h.1, Cfg.dropThr_setThr _ (Ne.symm hs)],
    (FMap.val_erase_of_ne _ (Ne.symm hs)).trans h.2⟩
  putOut x p₁ h _ := ⟨by rw [h.1]; rfl, h.2⟩
  dropOut h _ := ⟨by rw [h.1]; rfl, h.2⟩
  setTok Q h _ := ⟨by rw [h.1]; rfl, h.2⟩
  dropTok h _ := ⟨by rw [h.1]; rfl, h.2⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_setTree {σ σ' : Cfg 𝔸 S W Fml X} {s t : 𝔸}
    {e : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hs : σ.pool.val s = some (e, p)) (hts : t ≠ s)
    (e' : Tree (thrSigF 𝔸 Fml S).R X) :
    Step M sem (σ.setThr s e' p) g t B N (σ'.setThr s e' p) ∧ σ'.pool.val s = some (e, p) := by
  have hsm : s ∈ σ.pool.dom := FMap.mem_dom_of_eq_some hs
  obtain ⟨τ', hs', rfl, hs''⟩ := h.carry (R := fun σ τ => RTree s e e' p τ σ)
    (τ := σ.setThr s e' p) (g' := g) (proof_carries_tree s e e' p).flip ⟨rfl, hs⟩ hts rfl
    (FMap.val_insert_of_ne _ hts _) rfl (by
      intro z hz
      rw [Cfg.slots_setThr_tree hs, Cfg.part_setThr_tree hs]
      exact hz) (by
      intro a _ _ hap hao _ _
      exact ⟨fun h => hap (by rwa [Cfg.dom_setThr_tree hs] at h), hao,
        fun h => hap (h ▸ hsm)⟩) (by
      intro c₁ p₁ r' _ hr
      exact ⟨r', hr, by rw [Cfg.dropThr_setThr _ (Ne.symm hts)]; rfl,
        (FMap.val_erase_of_ne _ (Ne.symm hts)).trans hs⟩)
  exact ⟨hs', hs''⟩

theorem Exch.proof_tok_eq {K : KMap 𝔸} {t : 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ σ₀) :
    σ₀.tok = σ.tok := by
  cases hx <;> rfl

section Absorb

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {D : Finset 𝔸} {σ σ₀ σ' : Cfg 𝔸 S W Fml X} {b b' : Option ℕ} {K K' : KMap 𝔸}
  {q : E.Q} {s t : 𝔸} {e e' : Tree (thrSigF 𝔸 Fml S).R X} {p z : Part 𝔸 W Fml}
  {B N : Finset 𝔸} {acc : Bool}

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Pend.proof_front (hs : σ.pool.val s = some (e, p)) (he : IsThr e) (he' : IsThr e')
    (hch : Chain M sem (σ.stopPost sem s) (K'.get s) p e' e)
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem s) (K'.get s) e p)
    (hK : ∀ t, K.get t ⊆ K'.get t)
    (hx : Exch M sem K s σ σ₀) (hF : FitsAt sem σ₀ (E.part q) z)
    (hst : Step M sem σ₀ (E.part q) s B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hb : BudStep (AtThr σ s ∧ ¬ F q) b b') (hacc : acc = true → F q) :
    ∃ x', (gsys M sem E F).move (D, σ.setThr s e' p, (b, K', q)) acc x' ∧
      KLe E (D ∪ N ∪ supp z.1, σ', (b', K.add s B, q)) x' := by
  have hval : (σ.setThr s e' p).pool.val s = some (e', p) := FMap.val_insert_self _ _ _
  have hx' : Exch M sem K' s (σ.setThr s e' p) σ₀ := by
    cases hx with
    | same =>
      have h1 := Exch.swap (M := M) (sem := sem) (K := K') (c' := e) hval he' hch hsafe
      rwa [Cfg.setThr_setThr, Cfg.setThr_self hs] at h1
    | @swap c c'' p₀ ht hthr hch₀ hsafe₀ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
      have h1 := Exch.swap (M := M) (sem := sem) (K := K') (c' := c'') hval he'
        (hch.trans (hch₀.mono (hK s)))
        (hsafe₀.weaken (hK s) (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ hq => hq))
      rwa [Cfg.setThr_setThr] at h1
  have hcost : (AtThr σ s ∧ ¬ F q) ↔ (AtThr (σ.setThr s e' p) s ∧ ¬ F q) :=
    and_congr (iff_of_true ⟨e, p, hs, he⟩ ⟨e', p, hval, he'⟩) Iff.rfl
  exact ⟨(D ∪ N ∪ supp z.1, σ', (b', K'.add s B, q)),
    Or.inl (GThr.mk hx' hF hst hd (hb.congr hcost) hacc), rfl, rfl, rfl, rfl,
    fun t' => KMap.add_mono (hK t') s B⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Pend.proof_back (hsD : s ∈ D) (hs : σ.pool.val s = some (e, p)) (he : IsThr e)
    (he' : IsThr e') (hch : Chain M sem (σ.stopPost sem s) (K'.get s) p e' e)
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem s) (K'.get s) e p)
    (hK : ∀ t, K.get t ⊆ K'.get t) (hts : t ≠ s)
    (hx : Exch M sem K t σ σ₀) (hF : FitsAt sem σ₀ (E.part q) z)
    (hst : Step M sem σ₀ (E.part q) t B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hb : BudStep (AtThr σ t ∧ ¬ F q) b b') (hacc : acc = true → F q) :
    ∃ x', (gsys M sem E F).move (D, σ.setThr s e' p, (b, K', q)) acc x' ∧
      Pend M sem E (D ∪ N ∪ supp z.1, σ', (b', K.add t B, q)) x' := by
  have hpt : (σ.setThr s e' p).pool.val t = σ.pool.val t := FMap.val_insert_of_ne _ hts _
  -- the exchange, in the second pool
  obtain ⟨hs₀, hx'⟩ : σ₀.pool.val s = some (e, p) ∧
      Exch M sem K' t (σ.setThr s e' p) (σ₀.setThr s e' p) := by
    rcases hx.transfer (τ := σ.setThr s e' p) hpt rfl (hK t) with rfl | ⟨c, c', p₀, -, rfl, hx'⟩
    · exact ⟨hs, Exch.same⟩
    · refine ⟨(FMap.val_insert_of_ne _ (Ne.symm hts) _).trans hs, ?_⟩
      rwa [Cfg.setThr_comm _ (Ne.symm hts)] at hx'
  obtain ⟨hst', hs'⟩ := hst.proof_setTree hs₀ hts e'
  have hF' : FitsAt sem (σ₀.setThr s e' p) (E.part q) z := (fitsAt_setThr_tree hs₀).2 hF
  have hsB : s ∉ B := fun h =>
    Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hsD)
  have htok : σ'.tok.val s = σ.tok.val s := by
    rw [hst.tok_of hsB (FMap.mem_dom_of_eq_some hs'), hx.proof_tok_eq]
  refine ⟨(D ∪ N ∪ supp z.1, σ'.setThr s e' p, (b', K'.add t B, q)),
    Or.inl (GThr.mk hx' hF' hst' hd (hb.congr (and_congr (atThr_congr hpt).symm Iff.rfl)) hacc),
    Pend.mk (Finset.mem_union_left _ (Finset.mem_union_left _ hsD)) hs' he he' ?_ ?_
      (fun t' => KMap.add_mono (hK t') t B)⟩
  · rw [Cfg.stopPost_congr htok, KMap.get_add_of_ne K' (Ne.symm hts)]
    exact hch
  · rw [Cfg.stopPost_congr htok, KMap.get_add_of_ne K' (Ne.symm hts)]
    exact hsafe

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_absorb_sim :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (fun y x => KLe E y x ∨ Pend M sem E y x) where
  step _ _ _ _ hs := hs.elim
  bot _ _ _ hb := hb.elim
  move := by
    rintro y x acc y' (hR | hR) hm
    · obtain ⟨b', x', hx', hb', hR'⟩ :=
        (kle_sim (M := M) (sem := sem) (F := F)).move y x acc y' hR hm
      exact ⟨b', x', hx', hb', Or.inl hR'⟩
    · cases hR with
      | @mk D σ b K K' q s e e' p hsD hs he he' hch hsafe hK =>
        rcases hm with hm | hm
        · cases hm with
          | @mk _ _ σ₀ σ' _ b' _ _ t B N z _ hx hF hst hd hb hacc =>
            by_cases hts : t = s
            · subst hts
              obtain ⟨x', hx', hR'⟩ := Pend.proof_front hs he he' hch hsafe hK hx hF hst hd hb hacc
              exact ⟨acc, x', hx', id, Or.inl hR'⟩
            · obtain ⟨x', hx', hR'⟩ :=
                Pend.proof_back hsD hs he he' hch hsafe hK hts hx hF hst hd hb hacc
              exact ⟨acc, x', hx', id, Or.inr hR'⟩
          | @bot _ _ _ t p' _ ht hacc =>
            have hts : t ≠ s := fun h => by
              subst h
              obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
              obtain ⟨k, v, κ, h⟩ := he
              exact Tree.bot_ne_node _ _ h
            exact ⟨acc, _, Or.inl (GThr.bot
              ((FMap.val_insert_of_ne _ hts _).trans ht) hacc), id,
              Or.inr (Pend.mk hsD hs he he' hch hsafe hK)⟩
        · cases hm with
          | @mk _ _ σ' _ x' B N l z hF hm hmv hfit hd =>
            obtain ⟨b'', K'', q'⟩ := x'
            obtain ⟨hmE, hK'', hb''⟩ : E.move q B N l acc q' ∧ K'' = K ∧
                b'' = if acc = true then none else b := hm
            obtain rfl : K = K'' := hK''.symm
            have hsm : s ∈ σ.pool.dom := FMap.mem_dom_of_eq_some hs
            have hs' : σ'.pool.val s = some (e, p) := by rw [hmv.pool_eq]; exact hs
            have htok : σ'.tok.val s = σ.tok.val s := hmv.tok_of hF.out hsm
            obtain ⟨z', hF'⟩ := hfit
            refine ⟨acc, (D ∪ N ∪ supp z.1, σ'.setThr s e' p, (b'', K', q')), Or.inr ?_, id,
              Or.inr (Pend.mk (Finset.mem_union_left _ (Finset.mem_union_left _ hsD)) hs' he he'
                ?_ ?_ hK)⟩
            · exact EMove.mk (part := E.ghost.part)
                (mv := fun x B N l x' => E.ghost.move x B N l acc x')
                (q := (b, K', q)) (q' := (b'', K', q')) ((fitsAt_setThr_tree hs).2 hF)
                ⟨hmE, rfl, hb''⟩ (hmv.setThr hsm e' p) ⟨z', (fitsAt_setThr_tree hs').2 hF'⟩ hd
            · rw [Cfg.stopPost_congr htok]
              exact hch
            · rw [Cfg.stopPost_congr htok]
              exact hsafe

end Absorb

end Pool

end SSA
