module

public import Silmaril.SSA.LocalDivergence.Relay.Safety.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Thms
import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms

/-!
# The same example with supported invariants and known parts

All the hypotheses of Neel Krishnaswami's restricted forward comparison
other than name retention can hold together. See NOTICES/KrishnaswamiSSA
for attribution and source revision.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Retention

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

private theorem handling_sub (π : FinPerm ℤ) (hπ : ∀ a ∈ params, π a = a)
    {p : PartR} {n : ℕ} (h : Sub (handling wire n false) p) :
    Sub (handling wire n false) (π • p) := by
  obtain ⟨_, hj⟩ := h
  have h' := NomSepAlg.join_smul π hj
  rw [smul_handling, hπ wire (by simp [params])] at h'
  exact Sub.of_join_right h'

public theorem supports_J : Supports (↑params : Set ℤ) (J params) :=
  supports_set fun π hπ _ h => handling_sub π hπ h

public theorem supports_J' : Supports (↑params : Set ℤ) (J' params) :=
  supports_set fun π hπ _ h => handling_sub π hπ h

private theorem named_safe {X : Type} [Nominal ℤ X] {K : Set (X × PartR)} {p : PartR}
    {D : Finset ℤ} {v : Code (Unit ⊕ X)} (hk : Supports (↑params : Set ℤ) K)
    (hD : params ⊆ D) (hp : supp p ⊆ D)
    (hs : engine.SafeD sem (fun _ => sumPost Set.univ K) (fun _ => ∅) D v p) :
    engine.SafeD sem (fun D => sumPost Set.univ (Machine.namesPost K D)) (fun _ => ∅) D v p := by
  have hu : Supports (↑params : Set ℤ) (Set.univ : Set (Unit × PartR)) :=
    supports_set fun _ _ _ _ => trivial
  have hQ := (supports_sumPost hu hk).mono (Finset.coe_subset.mpr (Finset.union_subset hD hD))
  have hS : Supports (↑D : Set ℤ) (∅ : Set PartR) := supports_set fun _ _ _ h => h.elim
  have h := Machine.SafeD.names equivariant w1 sem_smul hQ hS hs.supports hp hs
  refine h.weaken le_rfl ?_ (fun _ _ _ _ h => h.1)
  rintro U V hUV ⟨a, p'⟩ ⟨h, hp'⟩
  cases a with
  | inl => trivial
  | inr => exact ⟨h, hp'.trans hUV⟩

public theorem named_unif :
    UnifHyp engine sem (Machine.namesPost (J params)) (Machine.namesPost (J' params))
      params source target project where
  hW := w1
  hM := persAct
  hE := equivariant
  hI := noInvent
  hsem := sem_smul
  hJ := fun _ _ h _ hj => ⟨hj.1, hj.2.trans h⟩
  hJ' := fun _ _ h _ hj => ⟨hj.1, hj.2.trans h⟩
  hcs := supports_source
  hcs' := supports_target
  hτs := supports_project
  hc D a p hD ha hp := named_safe supports_J hD hp.2 (unif.hc D a p hD ha hp.1)
  hc' D a p hD ha hp := named_safe supports_J' hD hp.2 (unif.hc' D a p hD ha hp.1)
  hτJ := fun _ _ _ hp => hp

public theorem drops_name : ¬ KeepsNames params (J params) project := by
  intro h
  let e : Entry := ((1, 2), 3)
  have he : (e, handling wire 1 false) ∈ J params := Sub.of_join_left (join_emp _)
  have hs := h e _ he
  have hx : (3 : ℤ) ∈ supp e := by simp [e, supp_prod, supp_name]
  have hf := hs hx
  simp [project, e, supp_prod, supp_nat, supp_name, params, seed, wire] at hf

end SSA.LocalDivergence.Relay.Proofs.Retention
