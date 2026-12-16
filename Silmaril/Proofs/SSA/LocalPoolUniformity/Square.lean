module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Transfer

/-! Equivalence of the two projected rounds for all four pool observations. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open SSA Nom SepAlg SSA.Pool Pool.PoolTraces.Uniformity
open scoped Pointwise ProdAlg

variable {m : Mode} {E : Test} [MulAction (FinPerm ℤ) E.Q] {q : E.Q} {D : Finset ℤ} {σ τ : ConfigO}
    {p : Share} {i : ℕ} {a b : Unit ⊕ ℤ}

private theorem showsRun (hc : ∀ r, Compare E r (D, σ, q) (D, τ, q)) :
    PoolLe (engine m) sem E D σ τ q where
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

private theorem requestLe (ha : canName a D) (hb : canName b D)
    (he : p.1 = clock i) (hs : SafeRet (engine m) sem D (request a) p)
    (ht : SafeRet (engine m) sem D (request b) p) :
    Pool.Le (engine m) sem D (request a) (request b) p := by
  have h (E : Test) [MulAction (FinPerm ℤ) E.Q] (G : Finset ℤ) (q : E.Q) (t : ℤ)
      (T : Tbl ℤ World Formula) (o : Option Formula) (hD : D ⊆ G) (hK : Start E G T t p o q) :
      PoolLe (engine m) sem E G (Cfg.one T t (request a) p o) (Cfg.one T t (request b) p o) q := by
    apply showsRun
    intro r
    have hk := hK.known (hs.supports.mono (Finset.coe_subset.2 hD))
    have h := Compare.before (r := r) (ha.trans hD) (hb.trans hD) he Active.one hk
    simp only [Cfg.one, Cfg.setThr, fmap_single_insert] at h
    exact h
  exact ⟨hs, ht,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).ends,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).covers,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).divAt,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).infs⟩

theorem square (l : ℤ) (hl : l ∈ D) (hm : (l, p) ∈ Machine.namesPost (entries _) D) :
    Pool.Equiv (engine m) sem D (projected l) (ranked (forget l)) p := by
  have hs : SafeRet (engine m) sem D (projected l) p :=
    (projectedSafe (Q := fun _ => Set.univ) l hl hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have ht : SafeRet (engine m) sem D (ranked ()) p :=
    (rankedSafe (Q := fun _ => Set.univ) () hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have ha : canName (.inr l) D := supp_subset (fun _ h => congrArg Sum.inr (h _ hl))
  have hb : canName (.inl ()) D := supp_subset (fun _ _ => rfl)
  rw [projection] at hs ⊢
  obtain ⟨_, hi⟩ := hm.1
  exact ⟨requestLe ha hb hi hs ht, requestLe hb ha hi ht hs⟩

end SSA.LocalPoolUniformity.Proofs
