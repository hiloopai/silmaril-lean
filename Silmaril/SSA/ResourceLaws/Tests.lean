module

import Silmaril.SSA.ResourceLaws.Thms

/-! Public client of the new ghost laws for Neel Krishnaswami's λ_lab. -/

namespace SSA.ResourceLaws.Client

open Ref SSA.Std Silmaril.SSA.FixIgnores Silmaril.SSA.FixIgnores.HeapExample

-- Standard allocation retains occupied keys. The theorem applies to all payloads.
example (b : Val ℕ) : ReflectsFit (model ℕ) ⟨.inl SEOp.alloc, b⟩ :=
  standard_fit .alloc b (by intro h; cases h)

-- A location-valued cell predicate does not reveal this other free location.
example : Nom.Res.mk ∅ (PUnit.unit, Heap.single 0 (.name 1)) ∉
    inhaleSet (ptAnyF (0 : ℕ)) SepAlg.emp :=
  (private_pointer 0 1 (by decide)).2

-- Derivations with the original standard specification and no signature axioms.
example : Der (specs ℕ) (HeapTypicality.effects ℕ) (.eqLab invariant
    (.fix .stoup body) (hv owns (.fix .stoup body)) invariant) :=
  cell_loop _

-- Typability of both ends cannot replace precision.
example : ¬ AgreeReg (RTm.havoc Balance.part Balance.once) Balance.once .top :=
  Balance.counterexample.2.2.2

end SSA.ResourceLaws.Client
