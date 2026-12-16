module

public import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Transfer

/-! The uniformity premise holds at every entry, for all four observations. -/

public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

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

private theorem requestLe (h0 : 0 ∈ D) (ha : canName i a D) (hb : canName i b D)
    (he : p.1 = emp) (hs : SafeRet machine sem D (request i a) p)
    (ht : SafeRet machine sem D (request i b) p) :
    Pool.Le machine sem D (request i a) (request i b) p := by
  have h (E : Obs) [MulAction (FinPerm ℤ) E.Q] (G : Finset ℤ) (q : E.Q) (t : ℤ)
      (T : Tbl ℤ World ℤ) (o : Option ℤ) (hD : D ⊆ G) (hK : Start E G T t p o q) :
      PoolLe machine sem E G (Cfg.one T t (request i a) p o) (Cfg.one T t (request i b) p o) q := by
    apply showsRun
    intro r
    have hk := hK.known (hs.supports.mono (Finset.coe_subset.2 hD))
    have h := Compare.before (r := r) (hD h0) (ha.trans hD) (hb.trans hD) he Active.one hk
    simp only [Cfg.one, Cfg.setThr, fmap_single_insert] at h
    exact h
  exact ⟨hs, ht,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).ends,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).covers,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).divAt,
    fun E _ G q t T o hD hK _ _ => (h E G q t T o hD hK).infs⟩

theorem square (x : ℕ × ℤ) (h0 : 0 ∈ D) (hx : x.2 ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    Pool.Equiv machine sem D (projected x) (ranked (forgetKey x)) p := by
  have hs : SafeRet machine sem D (projected x) p :=
    (projectedSafe (Q := fun _ => Set.univ) x h0 hx hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have ht : SafeRet machine sem D (ranked x.1) p :=
    (rankedSafe (Q := fun _ => Set.univ) x.1 h0 hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have ha : canName x.1 (.inr x.2) D := supp_subset (fun π hπ =>
    congrArg (fun k => (⟨some x.1, .inr k⟩ : sig.Act)) (hπ _ hx))
  have hb : canName x.1 (.inl ()) D := supp_subset (fun _ _ => rfl)
  rw [projection] at hs ⊢
  exact ⟨requestLe h0 ha hb hm.1 hs ht, requestLe h0 hb ha hm.1 ht hs⟩

end SSA.Pool.PoolTraces.Uniformity.Proofs
