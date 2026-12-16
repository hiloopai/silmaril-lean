module

public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

/-! Deadlock freedom without a termination argument in **Neel Krishnaswami**'s
*ssa-v2*. New proofs using his nominal decomposition of finite runs. -/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

namespace ParallelProofs

/-- Freshen the current round for safety's possibly larger set of known
names. Only the fixed parameters have to be preserved by the renaming. -/
private theorem round_exit (hE : M.Equivariant) {c : Tree S.R X} {D sc B : Finset 𝔸}
    {Q : Set (X × W)} {h g w w' : W} {x : X}
    (hs : M.Safe {emp} D c h (fun _ => Q)) (hj : Join h g w)
    (he : M.Exits c w B x w') (hf : Disjoint B sc) :
    ∃ (π : FinPerm 𝔸) (k : W), (∀ a ∈ sc, π a = a) ∧ Join k g (π • w') ∧ (π • x, k) ∈ Q := by
  obtain ⟨B₁, y, v, hav, eq⟩ := he.avoiding hE (D ∪ sc)
  obtain ⟨π, ep, hp, _⟩ := Res.exists_perm_of_mk_eq eq sc hf
    (hav.disjoint.mono_right Finset.subset_union_right)
  obtain ⟨k, _, _, rfl, hj', hg, hy⟩ :=
    Safe.exitsAv (hav.mono Finset.subset_union_left) hs rfl (join_emp h) hj
  obtain rfl := join_func (join_emp k) hj'
  exact ⟨π, k, hp, (show π • w' = v from congrArg Prod.snd ep).symm ▸ hg,
    (show π • x = y from congrArg Prod.fst ep).symm ▸ hy⟩

theorem dagger_not_blocked (hE : M.Equivariant) {c : X → Tree S.R (Y ⊕ X)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Set (Y × W)} {J : Set (X × W)}
    (hc : ∀ x h, (x, h) ∈ J → ∃ D, M.Safe {emp} D (c x) h (fun _ => sumPost Q J))
    (hn : ∀ x h, (x, h) ∈ J → ∀ g w, Join h g w → ¬ M.Blocked (c x) w)
    {x : X} {h g w : W} (hx : (x, h) ∈ J) (hj : Join h g w) :
    ¬ M.Blocked (Tree.dagger c x) w := by
  intro hb
  have hr := Halts.rounds hE hE.block hcs ((M.blocked_iff_halts _ _).mp hb)
    (D := sc ∪ supp x) Finset.Subset.rfl
  suffices aux : ∀ e v, M.RHalts (fun a w => M.step a w = some ∅) c sc e v →
      ∀ (π : FinPerm 𝔸), (∀ a ∈ sc, π a = a) → ∀ z k,
        π • e = c z → (z, k) ∈ J → Join k g (π • v) → False from
    aux _ _ (hr.mono Finset.subset_union_left) 1 (by simp) x h (one_smul ..) hx (by simpa)
  intro e v hr
  induction hr with
  | here hb =>
    intro π _ z k eq hJ hj
    have h := ((M.blocked_iff_halts _ _).mpr hb).smul hE π
    exact hn _ _ hJ _ _ hj (eq ▸ h)
  | @next _ _ v' B y he hf _ ih =>
    intro π hp z k eq hJ hj
    obtain ⟨D, hs⟩ := hc z k hJ
    have he' := he.smul hE π
    rw [eq] at he'
    have hf' : Disjoint (B.map π.toEmbedding) sc := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨b, hb', e⟩ := Finset.mem_map.mp ha
      have : b = a := π.toEmbedding.injective (e.trans (hp _ hb).symm)
      exact Finset.disjoint_left.mp hf (this ▸ hb') hb
    obtain ⟨τ, k', ht, hj', hJ'⟩ := round_exit hE hs hj he' hf'
    have hit : ∀ a ∈ sc, (τ * π) a = a := by
      intro a ha
      change τ (π a) = a
      rw [hp a ha, ht a ha]
    refine ih (τ * π) hit ((τ * π) • y) k' (hcs _ hit _) ?_ ?_
    · rw [mul_smul]
      exact hJ'
    · rwa [mul_smul]

variable {Fml : Type u} [Nominal 𝔸 Fml]
  {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {ρ : Type*} {Sf : ρ → SafeRel 𝔸 S W Fml X} {lt : ρ → ρ → Prop}
  {𝒬 : Set (X × Part 𝔸 W Fml)} {μ : Multiset ρ} {D : Finset 𝔸}
  {σ : St 𝔸 S X} {k g w : W}

theorem run_not_blocked (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) (hj : Join k g w) :
    ¬ M.withSched.Blocked (run σ) w := by
  apply dagger_not_blocked (withSched_equivariant hE) (c := body) (sc := ∅)
    (fun π _ σ => smul_body π σ) (Q := plus 𝒬)
    (J := {p | ∃ μ D, GoodPool tot sem lvl Sf 𝒬 μ D p.1 p.2}) _ _ ⟨μ, D, hG⟩ hj
  · rintro s h ⟨_, D', hgood⟩
    exact ⟨D', (hgood.body_safe hSt hW).conseq fun D'' =>
      sumPost_mono _ fun _ ⟨μ', _, h⟩ => ⟨μ', D'', h⟩⟩
  · rintro _ _ ⟨_, _, hgood⟩ _ _ hjoin
    exact (hgood.body_total hSt htot hjoin).2

end ParallelProofs
end SSA.Machine
