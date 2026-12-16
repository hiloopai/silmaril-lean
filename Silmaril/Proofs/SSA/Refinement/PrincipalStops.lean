module

public import Silmaril.SSA.Refinement.PrincipalStops.Defs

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

namespace Proofs

theorem okAt_iff :
    (∀ v, (sys M sem E).Reach u v → OkAt M sem Post Sp t v.1 v.2.1) ↔
      FreeQ M sem (only t Post) E u ∧ ∀ K, partsAt M sem E t u K ⊆ Sp K := by
  constructor
  · intro h
    refine ⟨fun v hr => ⟨(h v hr).nofault, (h v hr).out⟩, ?_⟩
    rintro K r ⟨σ, q, κ, hr, hs⟩
    exact (h _ hr).stop κ r hs
  · rintro ⟨h, hs⟩ ⟨K, σ, q⟩ hr
    exact ⟨(h _ hr).1, (h _ hr).2, fun κ r ht => hs K ⟨σ, q, κ, hr, ht⟩⟩

theorem initial_token (ht : t ∈ u.1) (hf : Free M sem E u)
    {K : Finset A} {r : Part A W F} (hr : r ∈ partsAt M sem E t u K) :
    u.1 ⊆ K ∧ ∃ Q, u.2.1.tok.val t = some Q ∧ r ∈ sem Q := by
  obtain ⟨σ, q, κ, run, hs⟩ := hr
  refine ⟨reach_names run, ?_⟩
  have eq := live_token ht run (FMap.mem_dom_of_eq_some hs)
  by_contra h
  exact free_iff_no_lFault.mp hf _ run
    ⟨t, _, r, hs, .stop rfl (fun Q he hm => h ⟨Q, eq.symm.trans he, hm⟩)⟩

theorem okAt_iff_of_token (ht : t ∈ u.1)
    (bound : ∀ Q, u.2.1.tok.val t = some Q → ∀ K, u.1 ⊆ K → sem Q ⊆ Sp K) :
    (∀ v, (sys M sem E).Reach u v → OkAt M sem Post Sp t v.1 v.2.1) ↔
      FreeQ M sem (only t Post) E u := by
  rw [okAt_iff, and_iff_left_iff_imp]
  intro hf K r hr
  obtain ⟨hk, Q, eq, hq⟩ := initial_token ht hf.free hr
  exact bound Q eq K hk hq

end Proofs

end SSA.Refinement.PrincipalStops
