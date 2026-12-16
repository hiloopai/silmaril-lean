module

public import Silmaril.SSA.LocalPoolUniformity.Labels.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Labels.Revised.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Concurrent.Thms

/-! Precision transports the comparison pointwise at the thread model.
It leaves the observer and all runs unchanged. -/

public section

namespace SSA.LocalPoolUniformity.Labels.Proofs

open Nom Ref
open scoped ProdAlg

private theorem leIff {X : Type} [Nominal ℤ X] {D : Finset ℤ} {c d : Code X} {p : Share} :
    Pool.LeRev model.Mt sem D c d p ↔ Pool.Le model.Mt sem D c d p :=
  ⟨fun h => ⟨h.safe.toPinned, h.safe'.toPinned, h.shows⟩,
    fun h => ⟨(Machine.SafeDRev.iff_pinned precise).2 h.safe,
      (Machine.SafeDRev.iff_pinned precise).2 h.safe', h.shows⟩⟩

theorem ceqIff {Γ l k} {L : LTyR threads.parts Γ l} {N : LTyR threads.parts Γ k}
    {t t' : CTm threads Γ l (.lab k)} :
    CEqLabRev (EqSemRev.pool threads equivariant noInvent w1 localActions) L t t' N ↔
      CEqLab equality L t t' N := by
  constructor
  · intro h γ x q hq D hx hp
    obtain ⟨hs, ht, u, v⟩ := h γ x q hq D hx hp
    exact ⟨hs.toPinned, ht.toPinned, leIff.1 u, leIff.1 v⟩
  · intro h γ x q hq D hx hp
    obtain ⟨hs, ht, u, v⟩ := h γ x q hq D hx hp
    exact ⟨(Machine.SafeDRev.iff_pinned precise).2 hs, (Machine.SafeDRev.iff_pinned precise).2 ht,
      leIff.2 u, leIff.2 v⟩

end SSA.LocalPoolUniformity.Labels.Proofs
