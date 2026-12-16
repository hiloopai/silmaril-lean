module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyNames.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyNames.lean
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

section Names

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_gfewer_sim :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) where
  step _ _ _ _ hs := hs.elim
  bot _ _ _ hb := hb.elim
  move u v acc u' hR hm := by
    obtain ⟨D₀, τ⟩ := v
    obtain ⟨hsub, rfl⟩ := hR
    rcases hm with hm | hm
    · cases hm with
      | @mk D σ σ₀ σ' b b' K q t B N z _ hx hF hs hd hb hacc =>
        exact ⟨acc, (D₀ ∪ N ∪ supp z.1, σ', (b', K.add t B, q)),
          Or.inl (GThr.mk hx hF hs (hd.mono_right (Finset.union_subset_union_left hsub)) hb
            hacc), id,
          Finset.union_subset_union_left (Finset.union_subset_union_left hsub), rfl⟩
      | @bot D σ x t p _ ht hacc =>
        exact ⟨acc, (D₀, σ, x), Or.inl (GThr.bot ht hacc), id, hsub, rfl⟩
    · obtain ⟨b', v', hv', hb', hsub', e⟩ :=
        (fewer_sim (M := M) (sem := sem) (E := E.ghost)).move u (D₀, u.2) acc u' ⟨hsub, rfl⟩ hm
      exact ⟨b', v', Or.inr hv', hb', hsub', e⟩

theorem proof_gmore_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (hFm : E.Marks F D₀) (s : Finset 𝔸) :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (GMore M sem E D₀ s) where
  step _ _ _ _ hs := hs.elim
  bot _ _ _ hb := hb.elim
  move u v acc u' hR hm := by
    obtain ⟨hD₀, hG, π, hπ, rfl⟩ := hR
    have hG' := hG.move hW hm
    rcases hm with hm | hm
    · cases hm with
      | @mk D σ σ₀ σ' b b' K q t B N z _ hx hF hs hd hb hacc =>
        obtain ⟨π', hπ', eσ, eq, eD, hd'⟩ := exists_more (s := s) hD₀ hG.known hπ hd
        have eK : π' • K = π • K := congrArg (fun y : E.ghost.Q => y.2.1) eq
        have eq' : π' • q = π • q := congrArg (fun y : E.ghost.Q => y.2.2) eq
        have hx' := hx.smul hE hsem π'
        have hF' := hF.smul hsem π'
        have hs' := hs.smul hE hsem π'
        rw [← hN.part π' hπ', eq'] at hF' hs'
        rw [eσ, eK] at hx'
        have hcost : (AtThr σ t ∧ ¬ F q) ↔ (AtThr (π • σ) (π' t) ∧ ¬ F (π • q)) :=
          and_congr (by rw [← eσ]; exact (atThr_smul_iff π').symm)
            (not_congr (hFm.smul_iff hπ q).symm)
        have h1 := GThr.mk (E := E) (F := F) (D := D.map π.toEmbedding ∪ s) (acc := acc) hx' hF'
          hs' hd' (hb.congr hcost) (fun h => hFm.smul π hπ q (hacc h))
        have e3 : ∀ x' : E.ghost.Q, x' = (b', K.add t B, q) → π' • x' =
            ((b', (π • K).add (π' t) (B.map π'.toEmbedding), π • q) :
              Option ℕ × KMap 𝔸 × E.Q) := by
          rintro _ rfl
          show ((b', π' • K.add t B, π' • q) : Option ℕ × KMap 𝔸 × E.Q) = _
          rw [KMap.smul_add, eK, eq']
        refine ⟨acc, ((D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s, π' • σ', _), Or.inl ?_, id,
          hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hG', π', hπ', rfl⟩
        show GThr M sem E F (D.map π.toEmbedding ∪ s, π • σ, (b, π • K, π • q)) acc _
        rw [more_names eD, e3 _ rfl]
        exact h1
      | @bot D σ x t p _ ht hacc =>
        refine ⟨acc, _, Or.inl (GThr.bot (t := π t) (p := π • p) ?_ ?_), id, hD₀, hG, π, hπ,
          rfl⟩
        · exact (FMap.smul_val_of_some π ht).trans
            (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))
        · exact fun h => hFm.smul π hπ _ (hacc h)
    · obtain ⟨b', v', hv', hb', hD₀', -, π', hπ', rfl⟩ :=
        (more_sim hW hE hsem hN.ghost s).move u _ acc u' ⟨hD₀, hG.known, π, hπ, rfl⟩ hm
      exact ⟨b', _, Or.inr hv', hb', hD₀', hG', π', hπ', rfl⟩

theorem proof_gcatch_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (hFm : E.Marks F D₀)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {Dp : Finset 𝔸} {π : FinPerm 𝔸}
    (hD₀ : D₀ ⊆ u₁.1) (hG : GInv M sem E u₁) (hπ : ∀ a ∈ D₀, π a = a)
    (h : (gsys M sem E F).Inf u₁) : (gsys M sem E F).Inf (Dp, π • u₁.2.1, π • u₁.2.2) :=
  (proof_gfewer_sim (M := M) (sem := sem) (E := E) (F := F)).inf
    (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2)
    (u := (u₁.1.map π.toEmbedding ∪ Dp, π • u₁.2.1, π • u₁.2.2)) ⟨Finset.subset_union_right, rfl⟩
    ((proof_gmore_sim hW hE hsem hN hFm Dp).inf (R := GMore M sem E D₀ Dp) ⟨hD₀, hG, π, hπ, rfl⟩ h)

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_gsys_names_mono {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool}
    (hm : (gsys M sem E F).move u acc u') : u.1 ⊆ u'.1 := by
  rcases hm with hm | hm
  · cases hm with
    | mk _ _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
    | bot _ _ => exact Finset.Subset.refl _
  · cases hm with
    | mk _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_greserve_move (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {J : Finset 𝔸}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool}
    (hm : (gsys M sem E F).move u acc u') (hJ : Disjoint J u'.1) :
    (gsys M sem E F).move (u.1 ∪ J, u.2) acc (u'.1 ∪ J, u'.2) := by
  have e : ∀ D N Z : Finset 𝔸, D ∪ N ∪ Z ∪ J = D ∪ J ∪ N ∪ Z := fun D N Z => by
    ext a
    simp only [Finset.mem_union]
    tauto
  have hd' : ∀ {B D N Z : Finset 𝔸}, B ⊆ N → Disjoint J (D ∪ N ∪ Z) → Disjoint B (D ∪ Z) →
      Disjoint B (D ∪ J ∪ Z) := fun hBN hJ hd => by
    rw [Finset.union_right_comm]
    exact Finset.disjoint_union_right.2 ⟨hd, (hJ.mono_right
      (hBN.trans (Finset.subset_union_right.trans Finset.subset_union_left))).symm⟩
  rcases hm with hm | hm
  · cases hm with
    | @mk D σ σ₀ σ' b b' K q t B N z _ hx hF hs hd hb hacc =>
      show (gsys M sem E F).move (D ∪ J, σ, (b, K, q)) acc
        (D ∪ N ∪ supp z.1 ∪ J, σ', (b', K.add t B, q))
      rw [e]
      exact Or.inl (GThr.mk hx hF hs (hd' hs.made_subset hJ hd) hb hacc)
    | bot ht hacc => exact Or.inl (GThr.bot ht hacc)
  · cases hm with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      show (gsys M sem E F).move (D ∪ J, σ, q) acc (D ∪ N ∪ supp z.1 ∪ J, σ', q')
      rw [e]
      exact Or.inr (EMove.mk hF hm hmv hfit (hd' (hB _ _ _ _ _ _ hm.1) hJ hd))

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_greserve (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {J : Finset 𝔸}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} (hr : (gsys M sem E F).Reach u u')
    (hJ : Disjoint J u'.1) : (gsys M sem E F).Reach (u.1 ∪ J, u.2) (u'.1 ∪ J, u'.2) := by
  induction hr with
  | refl => exact Sys.Reach.refl _
  | @tail u₁ u₂ _ ht ih =>
    rcases ht with ht | ⟨acc, ht⟩
    · exact ht.elim
    · exact (ih (hJ.mono_right (proof_gsys_names_mono ht))).trans
        (Sys.Reach.move (proof_greserve_move hB ht hJ))

theorem Exch.proof_mono {K K' : KMap 𝔸} {t : 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ σ₀)
    (hK : K.get t ⊆ K'.get t) : Exch M sem K' t σ σ₀ := by
  rcases hx.transfer (τ := σ) rfl rfl hK with rfl | ⟨c, c', p, -, rfl, hx'⟩
  · exact Exch.same
  · exact hx'

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_kle_sim : Sys.Sim (gsys M sem E F) (gsys M sem E F) (KLe E) where
  step _ _ _ _ hs := hs.elim
  bot _ _ _ hb := hb.elim
  move := by
    rintro y ⟨_, _, _, K', _⟩ acc y' ⟨rfl, rfl, rfl, rfl, hK⟩ hm
    rcases hm with hm | hm
    · cases hm with
      | @mk D σ σ₀ σ' b b' K q t B N z _ hx hF hs hd hb hacc =>
        exact ⟨acc, (D ∪ N ∪ supp z.1, σ', (b', K'.add t B, q)),
          Or.inl (GThr.mk (hx.proof_mono (hK t)) hF hs hd hb hacc), id, rfl, rfl, rfl, rfl,
          fun t' => KMap.add_mono (hK t') t B⟩
      | @bot D σ x t p _ ht hacc =>
        exact ⟨acc, _, Or.inl (GThr.bot ht hacc), id, rfl, rfl, rfl, rfl, hK⟩
    · cases hm with
      | @mk D σ σ' x x' B N l z hF hm hmv hfit hd =>
        obtain ⟨b, K, q⟩ := x
        obtain ⟨b'', K'', q'⟩ := x'
        obtain ⟨hmE, hK'', hb''⟩ : E.move q B N l acc q' ∧ K'' = K ∧
            b'' = if acc = true then none else b := hm
        obtain rfl : K = K'' := hK''.symm
        refine ⟨acc, (D ∪ N ∪ supp z.1, σ', (b'', K', q')), Or.inr ?_, id, rfl, rfl, rfl, rfl,
          hK⟩
        exact EMove.mk (part := E.ghost.part)
          (mv := fun x B N l x' => E.ghost.move x B N l acc x')
          (q := (b, K', q)) (q' := (b'', K', q')) hF ⟨hmE, rfl, hb''⟩ hmv hfit hd

end Names

end Pool

end SSA
