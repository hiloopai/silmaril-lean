module

public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z Z' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Z']

theorem DivD.proof_along_triv {D : Finset 𝔸} {c : Tree S.R Z} {w : W} (hd : M.DivD D c w) :
    M.ADiv (Env.triv 𝔸 W) D c w PUnit.unit := by
  refine ADiv.coind (fun D c w _ => M.DivD D c w) hd ?_
  rintro D c w q hd
  rcases hd.unfold with h0 | ⟨B, c', w', hs, hdis, hd'⟩
  · exact Or.inl h0
  · exact Or.inr ⟨w, B, c', w', w', join_emp w, hs, join_emp w', hdis, hd'⟩

theorem AgreeNom.proof_exitsTo (hE : M.Equivariant) {s : Finset 𝔸} {c c' : Tree S.R Z} {w : W}
    (hag : M.AgreeNom s c c' w) {o : Res 𝔸 (Z × W)} (ho : M.ExitsTo c w o) : M.ExitsTo c' w o := by
  obtain ⟨B, x, w', e, rfl⟩ := ho
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := e.avoiding hE s
  obtain ⟨B₂, x₂, w₂, e₂, heq₂⟩ := (hag.exits (Env.triv 𝔸 W) s PUnit.unit subset_rfl
    (Env.triv_named s) (Env.triv_supports _ _) (Env.triv_fits _ _) ∅ PUnit.unit _).1
    ⟨B₁, x₁, w₁, hav.along_triv, rfl⟩
  exact ⟨B₂, x₂, w₂, e₂.exits_triv.1, heq.trans heq₂⟩

theorem AgreeNom.proof_diverges (hE : M.Equivariant) (hI : M.NoInvent) {s : Finset 𝔸}
    {c c' : Tree S.R Z} {w : W} (hc : Supports (↑s : Set 𝔸) c) (hag : M.AgreeNom s c c' w)
    (hd : M.Diverges c w) : M.Diverges c' w := by
  obtain ⟨B, N, c₁, h₁, r, hdv⟩ := aDivAt_iff.1
    ((hag.divAt (Env.triv 𝔸 W) s PUnit.unit subset_rfl (Env.triv_named s)
      (Env.triv_supports _ _) (Env.triv_fits _ _) PUnit.unit).1
      (ADiv.divAt (hd.divD hE hI hc s).proof_along_triv))
  exact r.reaches_triv.diverges hdv.diverges_triv

theorem proof_psiRo_of_agreeNom {D : Finset 𝔸} {c c' : Tree S.R Z} {h : W}
    (hag : ∀ g w, Join h g w → M.AgreeNom (D ∪ supp w) c c' w)
    (hnf : ∀ g w, Join h g w → ¬ M.Faults c w) (hΨ : M.psiRo Z D c' h) : M.psiRo Z D c h := by
  intro g w hj
  refine ⟨hnf g w hj, ?_⟩
  rcases (hΨ g w hj).2 with h0 | ⟨x, h1⟩
  · exact Or.inl ((hag g w hj).trans h0)
  · exact Or.inr ⟨x, (hag g w hj).trans h1⟩

theorem AgreeNom.proof_oneOut (hE : M.Equivariant) (hI : M.NoInvent) {s : Finset 𝔸}
    {c c' : Tree S.R Z} {w : W} (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c')
    (hag : M.AgreeNom s c c' w) (hnf : ¬ M.Faults c w) (h : M.OneOut c' w) : M.OneOut c w := by
  refine ⟨hnf, ?_⟩
  rcases h.2 with ⟨hd, hne⟩ | ⟨o, ho, hnd, hu⟩
  · exact Or.inl ⟨hag.symm.proof_diverges hE hI hc' hd, fun o ho => hne o (hag.proof_exitsTo hE ho)⟩
  · exact Or.inr ⟨o, hag.symm.proof_exitsTo hE ho, fun hd => hnd (hag.proof_diverges hE hI hc hd),
      fun o' ho' => hu o' (hag.proof_exitsTo hE ho')⟩

theorem proof_psiDet_of_agreeNom (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {c c' : Tree S.R Z} {h : W} (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (hag : ∀ g w, Join h g w → M.AgreeNom (D ∪ supp w) c c' w)
    (hnf : ∀ g w, Join h g w → ¬ M.Faults c w) (hΨ : psiDet M Z D c' h) : psiDet M Z D c h := by
  rw [psiDet_iff] at hΨ ⊢
  intro g w hj
  have hsub : (↑D : Set 𝔸) ⊆ ↑(D ∪ supp w) := Finset.coe_subset.2 Finset.subset_union_left
  exact (hag g w hj).proof_oneOut hE hI (hc.mono hsub) (hc'.mono hsub) (hnf g w hj) (hΨ g w hj)

theorem NbAt.proof_of_cover {D : Finset 𝔸} {c : Tree S.R Z} {c' : Tree S.R Z'} {w : W}
    (hreach : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q q' : E.Q),
      D ∪ supp w ⊆ D₁ → E.Named D₁ → Supports (↑D₁ : Set 𝔸) q → E.Fits w q →
      ∀ (B N : Finset 𝔸) (c₁ : Tree S.R Z) (h' : W), M.ARuns E D₁ c w q B N c₁ h' q' →
        ∃ B' N' c₁' h'', M.ARuns E D₁ c' w q B' N' c₁' h'' q')
    (hends : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q q' : E.Q),
      D ∪ supp w ⊆ D₁ → E.Named D₁ → Supports (↑D₁ : Set 𝔸) q → E.Fits w q →
      M.AEnds E D₁ c' w q q' → M.AEnds E D₁ c w q q')
    (hnb : M.NbAt D c' w) : M.NbAt D c w := by
  intro E _ D₁ q q' hD hN hq hf B N c₁ h' r
  obtain ⟨B', N', c₁', h'', r'⟩ := hreach E D₁ q q' hD hN hq hf B N c₁ h' r
  exact hends E D₁ q q' hD hN hq hf (hnb E D₁ q q' hD hN hq hf B' N' c₁' h'' r')

theorem RefNom.proof_aEnds {s D₁ : Finset 𝔸} {c c' : Tree S.R Z} {w : W} (href : M.RefNom s c c' w)
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (q q' : E.Q) (hs : s ⊆ D₁) (hN : E.Named D₁)
    (hq : Supports (↑D₁ : Set 𝔸) q) (hf : E.Fits w q) (he : M.AEnds E D₁ c w q q') :
    M.AEnds E D₁ c' w q q' := by
  rcases he with ⟨B, N, x, h', e⟩ | ⟨B, N, c₁, h₁, r, hd⟩
  · obtain ⟨B', x', h'', e', -⟩ := href.exits E D₁ q hs hN hq hf N q' _ ⟨B, x, h', e, rfl⟩
    exact Or.inl ⟨B', N, x', h'', e'⟩
  · obtain ⟨B', N', c₁', h₁', r', hd'⟩ := aDivAt_iff.1
      (href.divAt E D₁ q hs hN hq hf q' (r.divAt (aDiv_still_iff.1 hd)))
    exact Or.inr ⟨B', N', c₁', h₁', r', aDiv_still_iff.2 hd'⟩

theorem NbAt.proof_of_agreeNom {D : Finset 𝔸} {c c' : Tree S.R Z} {w : W}
    (hag : M.AgreeNom (D ∪ supp w) c c' w) (hnb : M.NbAt D c' w) : M.NbAt D c w :=
  NbAt.proof_of_cover
    (fun E _ D₁ q q' hD hN hq hf _ _ _ _ r =>
      aCovers_iff.1 ((hag.covers E D₁ q hD hN hq hf q').1 r.covers))
    (fun E _ _ q q' hD hN hq hf he => (agreeNom_iff.1 hag).2.proof_aEnds E q q' hD hN hq hf he) hnb

theorem RelHalf.proof_aEnds {ρ : Finset 𝔸 → Z → Z' → W → Prop} {s D₁ : Finset 𝔸} {c : Tree S.R Z}
    {c' : Tree S.R Z'} {w : W} (hr : M.RelHalf ρ s c c' w) (E : Env 𝔸 W)
    [MulAction (FinPerm 𝔸) E.Q] (q q' : E.Q) (hs : s ⊆ D₁) (hN : E.Named D₁)
    (hq : Supports (↑D₁ : Set 𝔸) q) (hf : E.Fits w q) (he : M.AEnds E D₁ c w q q') :
    M.AEnds E D₁ c' w q q' := by
  rcases he with ⟨B, N, x, h', e⟩ | ⟨B, N, c₁, h₁, r, hd⟩
  · obtain ⟨B', x', e', -, -⟩ := hr.exits E D₁ q hs hN hq hf B N x h' q' e ∅
    exact Or.inl ⟨B', N, x', h', e'⟩
  · obtain ⟨B', N', c₁', h₁', r', hd'⟩ := aDivAt_iff.1
      (hr.divAt E D₁ q hs hN hq hf q' (r.divAt (aDiv_still_iff.1 hd)))
    exact Or.inr ⟨B', N', c₁', h₁', r', aDiv_still_iff.2 hd'⟩

theorem NbAt.proof_of_relNom {ρ : Finset 𝔸 → Z → Z' → W → Prop} {D : Finset 𝔸} {c : Tree S.R Z}
    {c' : Tree S.R Z'} {w : W} (hr : M.RelNom ρ (D ∪ supp w) c c' w) (hnb : M.NbAt D c' w) :
    M.NbAt D c w :=
  NbAt.proof_of_cover
    (fun E _ D₁ q q' hD hN hq hf _ _ _ _ r =>
      aCovers_iff.1 (hr.left.covers E D₁ q hD hN hq hf q' r.covers))
    (fun E _ _ q q' hD hN hq hf he => hr.right.proof_aEnds E q q' hD hN hq hf he) hnb

theorem ARuns.proof_of_bot {E : Env 𝔸 W} {D : Finset 𝔸} {c' : Tree S.R Z} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D (⊥ : Tree S.R Z) h q B N c' h' q') : c' = ⊥ := by
  generalize ht : (⊥ : Tree S.R Z) = t at r
  induction r with
  | refl D c h q => rfl
  | step _ hs _ _ _ _ =>
    subst ht
    exact (M.not_step_bot hs).elim
  | move _ _ _ _ _ ih => exact ih ht

theorem NbAt.proof_bot (D : Finset 𝔸) (w : W) : M.NbAt D (⊥ : Tree S.R Z) w := by
  intro E _ D₁ q q' _ _ _ _ B N c₁ h' r
  obtain rfl := r.proof_of_bot
  exact Or.inr ⟨B, N, ⊥, h', r, ADiv.bot _ _ _⟩

theorem proof_psiNb_of_psiRo {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hΨ : M.psiRo Z D c h) :
    psiNb M Z D c h := by
  intro g w hj
  refine ⟨(hΨ g w hj).1, ?_⟩
  rcases (hΨ g w hj).2 with h0 | ⟨x, h1⟩
  · exact NbAt.proof_of_agreeNom h0 (NbAt.proof_bot D w)
  · exact NbAt.proof_of_agreeNom h1 ((psiNb_ret D x w) emp w (join_emp w)).2

end Machine

end SSA
