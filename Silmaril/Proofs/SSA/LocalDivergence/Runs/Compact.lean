module

public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Successor
import Silmaril.Proofs.SSA.LocalDivergence.Rename

/-!
# A stationary divergence from arbitrarily late bottom cutoffs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

variable (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
  (hf : FiniteOutcomes M)

include hw hp he hs hf in
private theorem close {ρ : Cfg 𝔸 S W Fml (Y ⊕ A)}
    (body : FunSupports (↑D : Set 𝔸) c) (known : Known E D σ q) (sound : Sound M sem E (D, σ, q))
    (h : Frontier M sem E c D ρ σ q) : (sys M sem E).Div (D, σ, q) := by
  refine ⟨fun u => FunSupports (↑u.1 : Set 𝔸) c ∧ Known E u.1 u.2.1 u.2.2 ∧
    Sound M sem E u ∧ ∃ v, Frontier M sem E c u.1 v u.2.1 u.2.2,
    ⟨body, known, sound, _, h⟩, ?_⟩
  rintro ⟨D, σ, q⟩ ⟨body, known, sound, _, h⟩
  by_cases bot : σ.AtBot
  · exact .inl bot
  obtain ⟨_, h, ready⟩ := normalize body bot h
  obtain ⟨s, B, N, ρ', step, apart, cuts⟩ := successor hw hp he hs hf body h bot ready known sound.here
  obtain ⟨v, realStep, rel⟩ := step.rel h.whole (fun w y p hw hy nb => by
    obtain ⟨_, hy', eq⟩ := h.whole.thr hw
    rw [(Prod.mk.inj (Option.some.inj (hy.symm.trans hy'))).1, show _ = Tree.bind _ _ from eq]
    exact head_bnd _ nb (fun z e => ready s z p (e ▸ hw)))
  obtain ⟨r, fit⟩ := sound.here.fits
  have small := supp_subset (Cfg.supports_prod known.pool
    (supports_iff_supp.mpr (known.env.supp_part subset_rfl known.state)) fit.prod)
  rw [supp_prod] at small
  have sub := (Finset.union_subset_iff.mp small).1
  have st : (sys M sem E).step (D, σ, q) (D ∪ N, v, q) := by
    rw [← Finset.union_eq_left.mpr (sub.trans Finset.subset_union_left : supp r.1 ⊆ D ∪ N)]
    exact .mk fit realStep (by rwa [Finset.union_eq_left.mpr sub])
  exact .inr ⟨_, st, fun π fix => body π fun i hi => fix i (Finset.mem_union_left _ hi),
    Known.step hw known st, sound.step st, ρ', step.supports hw h.sup, rel, cuts⟩

include hw hp he hs hf in
theorem limit_div (body : FunSupports (↑D : Set 𝔸) c) (arg : supp a ⊆ D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p))
    (known : Known E D σ q) (sound : Sound M sem E (D, σ, q))
    (cuts : ∀ n, (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c (fun _ => ⊥) n a) p, q)) :
    (sys M sem E).Div (D, σ, q) := by
  let back : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) := Tree.ret (.inr a)
  obtain ⟨id, _, part⟩ := Cfg.supports_thr known.pool ht
  apply close (ρ := (Cfg.inl σ).setThr t back p) hw hp he hs hf body known sound
  have sup : Supports (↑D : Set 𝔸) back :=
    Machine.supports_ret_inr.mpr (supports_ret_selfD16 (supports_iff_supp.mpr arg))
  refine ⟨Cfg.supports_setThr (LocalDivergence.Proofs.inl_support known.pool) id sup
    (supports_iff_supp.mpr part), ?_, fun n => ?_⟩
  · have h : Bnd (Tree.dagger c) back (Tree.dagger c a) := by unfold Bnd back; rw [Tree.ret_bind]; rfl
    simpa only [Cfg.setThr_self ht] using (prel_inl (Tree.dagger c) σ).setThr t h p
  have low : PRel (CutGE c (fun _ => ⊥) n) InlRel (Cfg.inl σ) σ :=
    (prel_inl (Tree.cutOff c (fun _ => ⊥) n) σ).mono (fun _ _ eq => ⟨n, le_rfl, eq⟩) (fun _ _ h => h)
  exact ⟨_, low.setThr t ⟨n, le_rfl, by unfold back; rw [Tree.ret_bind]; rfl⟩ p, cuts n⟩

end Proofs
end SSA.Pool.RunLimit
