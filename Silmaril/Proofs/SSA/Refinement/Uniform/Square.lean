module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Dead

/-!
# The projected rounds agree on all five observations

Extends the simulation argument from Silmaril’s `PoolTraces.Uniformity`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

variable {E : Obs} [MulAction (FinPerm ℤ) E.Q] {q : E.Q} {D : Finset ℤ} {σ τ : ConfigO}
    {p : Share} {i : ℕ} {a b : Unit ⊕ ℤ}

private theorem showsRun (hc : ∀ r, Compare E r (D, σ, q) (D, τ, q)) :
    PoolLe machine sem E D σ τ q where
  ends σ' q' h := by
    obtain ⟨he, _, hr⟩ := h
    obtain ⟨r, hr⟩ := boundReach hr
    obtain ⟨⟨B, _, _⟩, hu, h⟩ := compareSim.reach (hc r) hr
    obtain ⟨rfl, hp⟩ := h.observations
    obtain rfl := hp he
    exact ⟨he, B, hu⟩
  covers q' h := by
    obtain ⟨_, _, hr⟩ := h
    obtain ⟨r, hr⟩ := boundReach hr
    obtain ⟨⟨B, σ', _⟩, hu, h⟩ := compareSim.reach (hc r) hr
    obtain rfl := h.observations.1
    exact ⟨B, σ', hu⟩
  divAt q' h := by
    obtain ⟨_, _, hr, hd⟩ := h
    obtain ⟨r, hr, hd⟩ := boundDiv hr hd
    obtain ⟨⟨B, σ', _⟩, hu, h⟩ := compareSim.reach (hc r) hr
    obtain rfl := h.observations.1
    exact ⟨B, σ', hu, compareSim.div h hd⟩
  infs hi := by
    obtain ⟨r, hi⟩ := boundInf hi
    exact compareSim.inf (hc r) hi

private theorem requestLe (h0 : 0 ∈ D) (ha : canName a D) (hb : canName b D)
    (he : p.1 = writer i) (hs : SafeRetRev machine sem D (request a) p)
    (ht : SafeRetRev machine sem D (request b) p) :
    Pool.LeRev machine sem D (request a) (request b) p ∧
      NoFault.LeS machine sem (fun _ => ∅) D (request a) (request b) p := by
  have h (E : Obs) [MulAction (FinPerm ℤ) E.Q] (G : Finset ℤ) (q : E.Q) (t : ℤ)
      (T : Tbl ℤ World ℤ) (o : Option ℤ) (hD : D ⊆ G) (hK : Start E G T t p o q) :
      PoolLe machine sem E G (Cfg.one T t (request a) p o) (Cfg.one T t (request b) p o) q := by
    apply showsRun
    intro r
    have hk := hK.known (hs.supports.mono (Finset.coe_subset.2 hD))
    have h := Compare.before (r := r) (hD h0) (ha.trans hD) (hb.trans hD) he Active.one hk
    simp only [Cfg.one, Cfg.setThr, fmap_single_insert] at h
    exact h
  refine ⟨⟨hs, ht, showsLeS_iff.mpr (fun E _ K q t T o sub st _ _ => h E K q t T o sub st)⟩,
    NoFault.Domain.of_safe hs, NoFault.Domain.of_safe ht, ?_⟩
  intro E _ K q t T o sub st ok fit
  refine ⟨h E K q t T o sub st, ?_⟩
  rintro _ rfl
  exact requestStuck he hs E K q t T o sub st ok fit

theorem safeLinked {Q : Finset ℤ → Set (Unit × Share)} {x : ℤ} (h0 : 0 ∈ D)
    (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    machine.SafeDRev sem (fun D => sumPost (Q D) (Machine.namesPost (entries ℤ) D))
      (fun _ => ∅) D (linked x) p :=
  safeIssue _ id (fun _ _ => rfl) h0 (fun _ h => congrArg Sum.inr (h _ hx)) hm.1 hm.2

theorem safeRanked {Q : Finset ℤ → Set (Unit × Share)} (h0 : 0 ∈ D)
    (hm : ((), p) ∈ Machine.namesPost (entries Unit) D) :
    machine.SafeDRev sem (fun D => sumPost (Q D) (Machine.namesPost (entries Unit) D))
      (fun _ => ∅) D (ranked ()) p :=
  safeIssue _ (fun _ => ()) (fun _ _ => rfl) h0 (fun _ _ => rfl) hm.1 hm.2

theorem safeProjected {Q : Finset ℤ → Set (Unit × Share)} {x : ℤ} (h0 : 0 ∈ D)
    (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    machine.SafeDRev sem (fun D => sumPost (Q D) (Machine.namesPost (entries Unit) D))
      (fun _ => ∅) D (projected x) p := by
  rw [projection]
  exact safeIssue _ (fun _ => ()) (fun _ _ => rfl) h0
    (fun _ h => congrArg Sum.inr (h _ hx)) hm.1 hm.2

theorem square {x : ℤ} (h0 : 0 ∈ D) (hx : x ∈ D)
    (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    Pool.EquivRev machine sem D (projected x) (ranked ()) p ∧
      NoFault.EquivS machine sem (fun _ => ∅) D (projected x) (ranked ()) p := by
  have hs : SafeRetRev machine sem D (projected x) p :=
    (safeProjected (Q := fun _ => Set.univ) h0 hx hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have ht : SafeRetRev machine sem D (ranked ()) p :=
    (safeRanked (Q := fun _ => Set.univ) h0 hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have ha : canName (.inr x) D := supp_subset (fun _ h => congrArg Sum.inr (h _ hx))
  have hb : canName (.inl ()) D := supp_subset (fun _ _ => rfl)
  rw [projection] at hs ⊢
  obtain ⟨_, hi⟩ := hm.1
  obtain ⟨f, f'⟩ := requestLe h0 ha hb hi hs ht
  obtain ⟨g, g'⟩ := requestLe h0 hb ha hi ht hs
  exact ⟨⟨f, g⟩, f', g'⟩

end Proofs

end SSA.Refinement.Uniform
