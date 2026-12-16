module

public import Silmaril.SSA.Refinement.PrincipalStops.Defs
import Silmaril.Proofs.SSA.Refinement.PrincipalStops

/-!
# Recovering the principal's stop guarantee from a pool invariant

Independent comparison for Neel Krishnaswami's *ssa-v2* at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
See `docs/ssa/ssa-v2/comparisons/pool-rules-865fa836.md`.
-/

public section

universe u

namespace SSA.Refinement.PrincipalStops

open Nom Pool NoFault
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {t : A} {u : Finset A × Cfg A S W F X × E.Q} {Post : Finset A → Set (X × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

/-- At a fixed state, this is exactly what must be added to the per-id
return invariant. The stop post may depend arbitrarily on knowledge. -/
theorem okAt_iff :
    (∀ v, (sys M sem E).Reach u v → OkAt M sem Post Sp t v.1 v.2.1) ↔
      FreeQ M sem (only t Post) E u ∧ ∀ K, partsAt M sem E t u K ⊆ Sp K :=
  Proofs.okAt_iff

/-- For an initially known id, a fault-free live stop is authorized
by the **initial** token. No assumptions on other ids or their returns. -/
theorem initial_token (ht : t ∈ u.1) (hf : Free M sem E u)
    {K : Finset A} {r : Part A W F} (hr : r ∈ partsAt M sem E t u K) :
    u.1 ⊆ K ∧ ∃ Q, u.2.1.tok.val t = some Q ∧ r ∈ sem Q :=
  Proofs.initial_token ht hf hr

/-- A bound on the actual token suffices. In particular, if the initial
token is absent, every stop post works for this known principal. -/
theorem okAt_iff_of_token (ht : t ∈ u.1)
    (bound : ∀ Q, u.2.1.tok.val t = some Q → ∀ K, u.1 ⊆ K → sem Q ⊆ Sp K) :
    (∀ v, (sys M sem E).Reach u v → OkAt M sem Post Sp t v.1 v.2.1) ↔
      FreeQ M sem (only t Post) E u :=
  Proofs.okAt_iff_of_token ht bound

/-- With no restriction on live stops, even an initially unknown id
can be designated as the only one allowed to return. -/
theorem okAt_iff_univ :
    (∀ v, (sys M sem E).Reach u v → OkAt M sem Post (fun _ => Set.univ) t v.1 v.2.1) ↔
      FreeQ M sem (only t Post) E u := by
  rw [okAt_iff, and_iff_left_iff_imp]
  exact fun _ _ => Set.subset_univ _

end SSA.Refinement.PrincipalStops
