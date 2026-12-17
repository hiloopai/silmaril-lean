module

import Silmaril.SSA.CASWorldBridge.Thms
import Silmaril.SSA.WholeToken.Thms

namespace SSA.CASWorldBridge.Client

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {f : F}

/-- The original unknown-view counterexample and its repair on the very same pool. -/
example (h : RInv R sem t g D (s, V) m σ) (hd : Detached sem f s σ) :
    ∃ U E τ p, D ⊆ E ∧ RInv R sem t g D (s, U) m σ ∧
      (∀ Q Sp G d z, ¬ World R sem Q Sp G D s U m d z) ∧
      Decomposition R t g s σ (m, τ) p ∧
      World R sem Set.univ Set.univ (p .env) E s U m (data t σ f p) (m, τ) := by
  obtain ⟨U, _, _, _, inv, bad⟩ := WholeToken.unknown_view h
  obtain ⟨τ, p, _, hp, hw⟩ := good inv (main_univ inv) hd
  exact ⟨U, _, τ, p, Finset.subset_union_left.trans Finset.subset_union_left,
    inv, fun _ _ _ _ _ w => bad w.vD, hp, hw⟩

/-- At fixed names, discharge the detached condition with the empty-part formula. -/
example (h : RInv R sem t g D (s, V) m σ) {τ : Tok A F}
    (hf : FitsAt sem σ g (R.erase m, τ)) (he : emp ∈ sem f)
    (hv : supp V ⊆ D) (hz : supp (m, τ) ⊆ D) :
    ∃ p, Decomposition R t g s σ (m, τ) p ∧
      World R sem Set.univ Set.univ (p .env) D s V m (data t σ f p) (m, τ) := by
  obtain ⟨p, hp⟩ := decompose h.rel.corr hf
  exact ⟨p, hp, (world_iff h hf hp (main_univ h) (Finset.Subset.refl D)).mpr
    ⟨hv, hz, fun _ _ _ _ => he⟩⟩

end SSA.CASWorldBridge.Client
