module

public import Silmaril.SSA.ConcurrentAudit.Variant.Defs
import Silmaril.Proofs.SSA.ConcurrentAudit.Variant

/-! New evidence for the M5 remark on infinite branching in
Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Variant

open SepAlg ExecutionComparison.Choice

/-- All runs terminate, including in every heap frame. -/
theorem total (x : State) : M.TripleTotal (Tree.dagger body x) {emp} (emptyPart Unit) :=
  Proofs.total x

/-- No invariant indexed by the usual order on ℕ certifies the initial
round, even with an arbitrary post and just partial correctness of each
decrease. This tests the variant premise for this particular body. -/
theorem no_nat_variant (I : ℕ → Set (State × W)) (Q : Set (Unit × W))
    (dec : ∀ x k, M.Triple (body x) {h | (x, h) ∈ I k}
      (sumPost Q {p | ∃ j, j < k ∧ p ∈ I j})) (k : ℕ) :
    (Sum.inl (), emp) ∉ I k :=
  Proofs.no_nat_variant I Q dec k

end SSA.ConcurrentAudit.Variant
