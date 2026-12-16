module

public import Silmaril.SSA.TraceComparison.Defs
import Silmaril.Proofs.SSA.TraceComparison.Silent
import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms

/-! Use Neel Krishnaswami's finite pool replay with a continuation
that agrees with the source at bottom and with the target elsewhere. -/

public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml Y}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
  {D : Finset 𝔸} {q q' : E.Q} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

namespace Proofs

section Replay

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A} {B : Finset 𝔸}

private theorem bind_bottom {I : Type u} {R : I → Type u} {b : Tree R (Y ⊕ A)}
    {d₁ d₂ : A → Tree R Y} (hk : ∀ x, d₁ x = ⊥ → d₂ x = ⊥)
    (hb : Tree.bind b (Sum.elim Tree.ret d₁) = ⊥) :
    Tree.bind b (Sum.elim Tree.ret d₂) = ⊥ := by
  rcases Tree.bind_eq_bot hb with h | ⟨y | x, h, he⟩
  · rw [h, Tree.bot_bind]
  · exact (Tree.bot_ne_ret y he.symm).elim
  · rw [h, Tree.ret_bind]
    exact hk x he

theorem reach_bot_cutOff (hk : ∀ x, Tree.dagger c x = ⊥ → d x = ⊥)
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (B, ρ, q'))
    (hb : ρ.AtBot) :
    ∃ n υ, (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c d n a) p o, q) (B, υ, q') ∧
      υ.AtBot := by
  let start : Cfg 𝔸 S W Fml (Y ⊕ A) := Cfg.one T t (Tree.rounds c 0 a) p o
  have hl : PRel (Bnd (Tree.dagger c)) InlRel start (Cfg.one T t (Tree.dagger c a) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨Tree.dagger_rounds c 0 a, rfl⟩, MRel.empty, rfl⟩
  obtain ⟨n, hn⟩ := cut_reach d hr start hl
  have hc : PRel (CutGE c d n) InlRel start (Cfg.one T t (Tree.cutOff c d n a) p o) := by
    refine ⟨rfl, rfl, MRel.single t ⟨⟨n, le_rfl, ?_⟩, rfl⟩, MRel.empty, rfl⟩
    exact (Tree.ret_bind (Sum.inr a : Y ⊕ A) (Sum.elim Tree.ret (Tree.cutOff c d n))).symm
  obtain ⟨υ, _, hreach, hl', hc'⟩ := hn _ hc
  obtain ⟨i, r, hi⟩ := hb
  obtain ⟨b, hb, e⟩ := hl'.thr' hi
  obtain ⟨_, hu, m, _, rfl⟩ := hc'.thr hb
  have hd : ∀ x, Tree.dagger c x = ⊥ → Tree.cutOff c d m x = ⊥ :=
    fun x hx => bind_bottom hk ((Tree.dagger_rounds c m x).symm.trans hx)
  exact ⟨n, υ, hreach, i, r, (bind_bottom hd e.symm) ▸ hu⟩

end Replay

variable [∀ k, Nominal 𝔸 (S.Arg k)] {Z : Type u}
  [Nominal 𝔸 A] [Nominal 𝔸 Z] [Nominal 𝔸 Y]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  {sd s : Finset 𝔸} {c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {τ : A → Z}
  (H : UnifHyp M sem J J' sd c c' τ)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

include H hle in
theorem unif_divAt_of_reach_bot [MulAction (FinPerm 𝔸) E.Q]
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml} {a : A}
    (hsd : sd ⊆ s) (ha : Supports (↑s : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J s) (hs : s ⊆ D) (hk : Start E D T t p o q)
    (ho : StopOk sem (fun _ => ∅) o) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    {B : Finset 𝔸} (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (B, ρ, q'))
    (hb : ρ.AtBot) : DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' := by
  classical
  let k := fun x => Tree.dagger c' (τ x)
  let d := fun x => if Tree.dagger c x = ⊥ then ⊥ else k x
  have keep : ∀ x, Tree.dagger c x = ⊥ → d x = ⊥ := fun x h => ite_eq_left h
  obtain ⟨n, υ, hr', hb'⟩ := reach_bot_cutOff keep hr hb
  have hkf : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret k) := by
    rintro π hπ (y | x)
    · exact Tree.smul_ret π y
    · exact (H.hcs'.dagger π hπ (τ x)).trans (congrArg (Tree.dagger c') (H.hτs π hπ x))
  have hdf : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret d) := by
    rintro π hπ (y | x)
    · exact Tree.smul_ret π y
    · change π • d x = d (π • x)
      have e : Tree.dagger c (π • x) = ⊥ ↔ Tree.dagger c x = ⊥ := by
        rw [← H.hcs.dagger π hπ x]
        nth_rw 1 [← Tree.smul_bot π]
        exact smul_left_cancel_iff π
      by_cases h : Tree.dagger c x = ⊥
      · rw [keep x h, keep _ (e.mpr h), Tree.smul_bot]
      · simp only [d, ite_eq_right h, ite_eq_right (mt e.mp h)]
        exact hkf π hπ (.inr x)
  have comp : Le M sem s (Tree.cutOff c d n a) (Tree.cutOff c k n a) p := by
    refine LeS.bind_right H.hW H.hM H.hE H.hI H.hsem ?_ (fun _ _ _ => Set.Subset.rfl)
      hdf hkf hsd (safeD_rounds H.hcs H.hc n hsd ha hm) ?_
    · rintro D₁ D₂ h ⟨y | x, p'⟩ hx
      · exact trivial
      · exact H.hJ D₁ D₂ h hx
    · rintro G (y | x) p' hg hx hj
      · exact LeS.refl (Machine.safeD_ret (Machine.supports_ret_inl.mp hx) trivial)
      · change Le M sem G (d x) (k x) p'
        have he := Machine.supports_ret_inr.mp hx
        by_cases h : Tree.dagger c x = ⊥
        · rw [keep _ h, ← h]
          exact unif_of_bot H hle (hsd.trans hg) he hj h
        · rw [show d x = k x from ite_eq_right h]
          exact LeS.refl (Machine.SafeD.dagger H.hcs' H.hc' (hsd.trans hg)
            (supports_ret_image H.hτs (hsd.trans hg) he) (H.hτJ G x p' hj))
  have horder := comp.trans (Le.unif_cutOff H hle n hsd ha hm)
  exact horder.shows.divAt E D q t T o hs hk ho (fits_one_iff.mp hf) q' ⟨B, υ, hr', .of_bot hb'⟩

end Proofs
end SSA.Pool.RoundPrefix
