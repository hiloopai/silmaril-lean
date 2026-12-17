module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Thms
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms

/-!
# Combine the marked-run argument with Krishnaswami’s five-clause order

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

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

theorem leRet (H : UnifHypRev M sem (Machine.namesPost J) J' sd c c' τ)
    (stable : ∀ π : FinPerm 𝔸, (∀ i ∈ sd, π i = i) → ∀ x p, (x, p) ∈ J → (π • x, π • p) ∈ J)
    (sq : ∀ D x p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) →
      (x, p) ∈ Machine.namesPost J D → LeRet M sem D (Tree.bind (c x) (Tree.rmap τ)) (c' (τ x)) p)
    (branch : LocalDivergence.FiniteBranching M sem (Y ⊕ A')) (no : ¬ Recurs M sem J sd c τ)
    (base : sd ⊆ D) (sx : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (entry : (a, p) ∈ Machine.namesPost J D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have old : Square M sem J J' sd c c' τ := by
    refine ⟨H, stable, fun V x r sub supp inv => ?_⟩
    have first := H.safe_rmap sub (H.hc V x r sub supp inv)
    have second := H.hc' V _ r sub (supports_ret_image H.hτs sub supp) (H.hτJ V x r inv)
    exact (sq V x r sub supp inv).leS (first.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))
      (second.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))
  have fin := showsFin_unif_runs H.runs sq base sx entry
  refine ⟨H.runs.valid_dagger base sx entry,
    H.runs.valid_dagger' base (supports_ret_image H.hτs base sx) (H.hτJ _ _ _ entry),
    ⟨fin.ends, fin.covers, ?_, ?_⟩, ?_⟩
  · intro E _ U q t T o sub st _ fit q' yes
    exact LocalDivergence.transfer_divAt H.toPinned (fun d a p s x h => (old.round d a p s x h).toPinned)
      branch (base.trans sub) (sx.mono (Finset.coe_subset.mpr sub)) (H.hJ D U sub entry) st fit yes
  · intro E _ U q t T o sub st _ fit yes
    have sa := supp_subset fun π hπ => Tree.ret_inj ((Tree.smul_ret π a).symm.trans (sx π hπ))
    exact infs_of_not_recurs ⟨H.runs, stable, sq⟩ no ((Finset.union_subset base sa).trans sub) entry.1 st fit yes
  · intro E _ U q t T o sub st sp fit q' stuck
    obtain ⟨n, cut⟩ := stuck_cut (fun x => Tree.dagger c' (τ x)) stuck
    exact (LeRet.unif_cutOff_runs H.runs sq n base sx entry).stuck E U q t T o sub st sp
      (fits_one_iff.mp fit) q' cut

end Proofs
end SSA.Pool.UniformSwap.Contact
