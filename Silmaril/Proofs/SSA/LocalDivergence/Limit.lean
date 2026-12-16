module

public import Silmaril.SSA.LocalDivergence.Orbits.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Choose

/-! Close the stationary limit by coinduction on one actual pool. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

variable {ρ : Cfg A S W F (X ⊕ Y)}
  (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

include H in
theorem limit_div (hf : FiniteBranching M sem (X ⊕ Z)) (hsd : sd ⊆ D)
    {z : Z} (ht : σ.pool.val t = some (Tree.dagger c' z, p))
    (ha : Supports (↑D : Set A) (Tree.ret z : Tree (thrSigF A F S).R Z)) (hj : (z, p) ∈ J' D)
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q))
    (hd : ∀ n, (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c' (fun _ => ⊥) n z) p, q)) :
    (sys M sem E).Div (D, σ, q) := by
  refine ⟨fun v => sd ⊆ v.1 ∧ Known E v.1 v.2.1 v.2.2 ∧
      ∃ ρ, Family M sem E J' c' t v.1 ρ v.2.1 v.2.2,
    ⟨hsd, hk, initial_family H ht ha hj hk hg hd⟩, ?_⟩
  rintro ⟨D, σ, q⟩ ⟨hD, hk, ρ, h⟩
  by_cases hb : σ.AtBot
  · exact .inl hb
  obtain ⟨u, h, hn⟩ := normalize H hD h hb
  obtain ⟨s, B, N, ρ', hs, hd, hc⟩ := choose_next H hf hD h hb hn hk
  obtain ⟨v, hs', hr⟩ := hs.rel h.uncut (fun w y p hw hy hwb => by
    obtain ⟨y', hy', he⟩ := h.uncut.thr hw
    have eq := (Prod.mk.inj (Option.some.inj (hy.symm.trans hy'))).1
    rw [eq, show y' = Tree.bind _ _ from he]
    exact head_bnd _ hwb (fun z e => hn s z p (e ▸ hw)))
  obtain ⟨r, hr'⟩ := h.uncut.fits_iff.mpr h.shadow.fits
  have hsmall := supp_subset (Cfg.supports_prod hk.pool
    (supports_iff_supp.mpr (hk.env.supp_part subset_rfl hk.state)) hr'.prod)
  rw [supp_prod] at hsmall
  have hh := (Finset.union_subset_iff.mp hsmall).1
  have he : (sys M sem E).step (D, σ, q) (D ∪ N, v, q) := by
    rw [← Finset.union_eq_left.mpr (hh.trans Finset.subset_union_left : supp r.1 ⊆ D ∪ N)]
    exact .mk hr' hs' (by rwa [Finset.union_eq_left.mpr hh])
  exact .inr ⟨_, he, hD.trans Finset.subset_union_left, Known.step H.hW hk he, ρ',
    h.shadow.step (syncPost_mono H.hJ') hs hd, hs.supports H.hW h.sup, hr, hc⟩

include H hle in
theorem transfer_div (hfin : FiniteBranching M sem (X ⊕ Z)) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p))
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q)) (hd : (sys M sem E).Div (D, σ, q)) :
    (sys M sem E).Div (D, σ.setThr t (Tree.dagger c' (τ a)) p, q) := by
  have hy := supports_ret_image H.hτs hsd ha
  have hj' := H.hτJ D a p hj
  have hv := Machine.SafeD.dagger H.hcs' H.hc' hsd hy hj'
  refine limit_div H hfin hsd (FMap.val_insert_self _ _ _) hy hj' (hk.setThr ht hv.supports)
    (hg.setThr ht hv subset_rfl (stopOk_empty _)) fun n => ?_
  rw [Cfg.setThr_setThr]
  exact stationary_cuts H hle hsd ha hj ht hk hg hd n

include H hle in
theorem transfer_divAt (hfin : FiniteBranching M sem (X ⊕ Z)) {T : Tbl A W F} {o : Option F}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y))
    (hj : (a, p) ∈ J D) (hs : Start E D T t p o q)
    (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' := by
  by_contra hn
  obtain ⟨_, _, _, _, _, h⟩ := reachable_separation H hle hsd ha hj hs hf hd hn
  exact h.fails ⟨_, _, .refl _,
    transfer_div H hle hfin h.params h.entry h.inv h.thread h.known h.good h.diverges⟩

end SSA.LocalDivergence.Proofs
