module

public import Silmaril.SSA.Refinement.UniformSwap.RankSeparation.Defs
public import Silmaril.SSA.Refinement.RunUniformity.Stall.Thms

/-!
# Finite words and infinite runs leave only unbounded well-founded tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Proofs

theorem not_roundRank_iff_gap (H : Square M sem J J' sd c c' τ) :
    ¬ RoundRank M sem (Machine.namesPost J) sd c c' τ ↔
      RoundGap M sem (Machine.namesPost J) sd c c' τ := by
  constructor
  · intro fail
    unfold RoundRank RankAt at fail
    push Not at fail
    obtain ⟨k, D, x, p, env, mem, E, act, T, t, o, q, st, fit, yes, no⟩ := fail
    obtain ⟨base, sx⟩ := Finset.union_subset_iff.mp env
    have cmp := H.round D x p base (supports_ret_selfD16 (supports_iff_supp.mpr sx)) mem
    have words := ((PoolTraces.History.shows_iff.mp cmp.toPinned.shows) E D q t T o (Finset.Subset.refl _)
      st (stopOk_empty _) fit).1
    have inf := cmp.shows.infs E D q t T o (Finset.Subset.refl _) st (stopOk_empty _) fit
    refine ⟨D, x, p, env, mem, E, act, T, t, o, q, st, fit, ?_⟩
    apply (not_below_iff _ inf).mp (fun h => no (h k yes))
    exact fun n h => (count_iff n).mpr (PoolTraces.MarkBudget.can_of_histories words ((count_iff n).mp h))
  · rintro ⟨D, x, p, env, mem, E, act, T, t, o, q, st, fit, gap⟩ cmp
    obtain ⟨k, yes, no⟩ := gap.test
    exact no (cmp k D x p env mem E T t o q st fit yes)

end Proofs

end SSA.Pool.UniformSwap
