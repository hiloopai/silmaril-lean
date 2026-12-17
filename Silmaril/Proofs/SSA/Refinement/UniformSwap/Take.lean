module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Transfer

/-!
# The target handoff with a supported guess

Adapted from Neel Krishnaswami’s `BdryD16.take` and `start` in `PoolLoopCong4`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

theorem take (H : Square M sem J J' sd c c' τ)
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ)
    {acc : Bool}
    {w₁ w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (hV : (sys M sem (E.loop M sem c' F)).Reach
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), false)) w₁)
    (hmv : (sys M sem (E.loopCD16 M sem (Allowed J D τ) c τ F)).move w₁ acc w₂)
    (hTk : Take E (GoesD16 (Allowed J D τ) c τ)
      (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2) w₁ acc w₂)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hBw : BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) v')
    (hrv : (sys M sem E).Reach (D_R, σ, q) v') :
    ∃ (a₂ : A) (b' : A') (r' : Part 𝔸 W Fml),
      w₁.2.1.out.val t = some (Sum.inr b', r') ∧ (w₁.2.2.2 = true ∨ F w₁.2.2.1.2.2) ∧
      v'.2.2 = w₁.2.2.1.2.2 ∧
      BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b' r' ∧
      BRel sem E (Tree.go c') (w₂.1, w₂.2.1, w₂.2.2.1)
        (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) r', v'.2.2) ∧
      KeptRev M sem t (fun _ => ∅) w₂.1 w₂.2.1 w₂.2.2.1.2.1 := by
  obtain ⟨Dw, σw, ⟨σ₂, g₁w, qw⟩, flw⟩ := w₁
  obtain ⟨D₂, σ₂', x₂'⟩ := w₂
  obtain ⟨D₃, σ₃, q₃⟩ := v'
  obtain ⟨s, b', r', u, g₁', ho, hRs, hfl, hsp, hso, hside', hDw, hw₂⟩ := hTk
  obtain ⟨a₂, hlam, hK₂, rfl⟩ :
      ∃ a₂, τ a₂ = b' ∧ (a₂, r') ∈ Allowed J D τ ∧ u = Tree.dagger c a₂ := hRs
  have hDw' : Dw ⊆ D₂ := hDw
  have hw₂' : (σ₂', x₂') = ((σw.dropOut s).dropTok s,
      (((σ₂.setThr s (Tree.dagger c a₂) r').putTok s (σw.tok.val s), g₁', qw), flw || acc)) := hw₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw₂'
  -- the result is of `t`, in the invariant
  have rounds := safeD_roundsRev H.hcs' H.hc' m hB.base hB.supR hB.memR
  have hKw : KeptRev M sem t (fun D => sumPost Set.univ (J' D)) Dw σw g₁w :=
    KeptRev.reach (E := E.loop M sem c' F) (sumPost_mono H.hJ') hV
      (kept_oneD16 (split_fitsD16 hB.thr hB.good.fits hside _) rounds)
  obtain ⟨rfl, hmem⟩ := hKw.out s _ _ ho
  have hmem' : (b', r') ∈ J' Dw := hmem
  have hDDw : D ⊆ Dw := reach_names hV
  have hKnw : Known (E.loop M sem c' F) Dw σw ((σ₂, g₁w, qw), flw) :=
    Known.reach H.hW hV (roundKnown H hB H.hcs' hF hside rounds.supports)
  obtain ⟨htw, hbw, hrw⟩ := Cfg.supports_out hKnw.pool ho
  have hp : σw.pool.val s = none := by
    obtain ⟨wz, hFz⟩ := hKw.good.fits
    exact FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hFz.out hm (FMap.mem_dom_of_eq_some ho)
  have hdom : ∀ s', s' ∈ σw.out.dom → s' = s := fun s' hs' => by
    obtain ⟨⟨x, p'⟩, hx⟩ := FMap.mem_dom_iff.1 hs'
    exact (hKw.out s' x p' hx).1
  -- the pool of the loop of `c'`
  obtain ⟨hthr₃, rfl, hnext⟩ := BRel.take (D₂ := D₂) (D_L := D₂) hBw ho hp hdom hside'
  have hD₃ : D₃ ⊆ Dw := BRel.subD16 hBw
  have hK₃ : Known E D₃ σ₃ q₃ := Known.reach H.hW hrv hB.known
  have hG₃ : GoodRev M sem D₃ σ₃ (E.part q₃) := GoodRev.reach hrv hB.good
  have hfit : Fits sem (σ₃.setThr s (Tree.dagger c a₂) r') (E.part q₃) := by
    obtain ⟨-, -, -, hrest⟩ := replace_start hthr₃ hG₃.fits
    exact (hrest _).2
  -- the states
  have hsd₂ : sd ⊆ D₂ := hB.base.trans (hDDw.trans hDw')
  have hsupb : Supports (↑Dw : Set 𝔸) b' := fun π hπ =>
    Sum.inr.inj ((supports_iff_supp.2 hbw) π hπ)
  have hsupR : Supports (↑D₂ : Set 𝔸) (Tree.ret b' : Tree (thrSigF 𝔸 Fml S).R A') :=
    supports_ret_selfD16 (hsupb.mono (Finset.coe_subset.2 hDw'))
  have hc₀ : supp (τ a₂) ⊆ Dw := by rw [hlam]; exact supp_subset hsupb
  have ha₂ : supp a₂ ⊆ Dw := hK₂.2.trans (Finset.union_subset (Finset.union_subset hDDw hc₀) hrw)
  have hsupL : Supports (↑D₂ : Set 𝔸) (Tree.ret a₂ : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (supports_iff_supp.2 (ha₂.trans hDw'))
  have hmemR : (b', r') ∈ J' D₂ := H.hJ' Dw D₂ hDw' hmem'
  have hmemL : (a₂, r') ∈ Machine.namesPost J D₂ :=
    ⟨hK₂.1, hrw.trans hDw'⟩
  -- no result is left
  have hK₂' : KeptRev M sem s (fun D => sumPost Set.univ (J' D)) D₂ ((σw.dropOut s).dropTok s)
      g₁' :=
    KeptRev.sys_move (E := E.loopCD16 M sem (Allowed J D τ) c τ F) (sumPost_mono H.hJ')
      (u := (Dw, σw, ((σ₂, g₁w, q₃), flw))) hKw hmv
  refine ⟨a₂, b', r', ho, hfl, rfl,
    ⟨hD₃.trans hDw', hsd₂, hthr₃, hK₃, hG₃, hlam, hmemL, hmemR, hsupL, hsupR⟩,
    hnext hfit hDw' (Finset.Subset.refl _), hK₂'.gone hp fun s' => ?_⟩
  by_cases hs' : s' = s
  · subst hs'
    exact FMap.val_erase_self _ _
  · show (σw.out.erase s).val s' = none
    rw [FMap.val_erase_of_ne _ hs']
    exact FMap.not_mem_dom_iff.1 fun hm => hs' (hdom s' hm)

theorem start (H : Square M sem J J' sd c c' τ) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : τ a = b) (hmL : (a, p) ∈ Machine.namesPost J D) (hmR : (b, p) ∈ J' D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D D (Cfg.one T t (Tree.dagger c' b) p o) q a b p := by
  have hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' b) p :=
    Machine.SafeDRev.dagger H.hcs' H.hc' hsd hb hmR
  exact ⟨Finset.Subset.refl D, hsd, FMap.val_single_self _ _, hK.known hs.supports,
    good_one_of_safeDRev hs (Finset.Subset.refl D) (stopOk_empty _) (fits_one_iff.1 hF), heq, hmL,
    hmR, ha, hb⟩

end Proofs

end SSA.Pool.UniformSwap
