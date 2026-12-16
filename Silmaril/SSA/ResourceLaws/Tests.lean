module

import Silmaril.SSA.ResourceLaws.Thms

/-! Public client of the new ghost laws for Neel Krishnaswami's λ_lab. -/

namespace SSA.ResourceLaws.Client

open Ref SSA.Std Silmaril.SSA.FixIgnores Silmaril.SSA.FixIgnores.HeapExample

-- Standard allocation retains occupied keys. The theorem applies to all payloads.
example (b : Val ℕ) : ReflectsFit (model ℕ) ⟨.inl SEOp.alloc, b⟩ :=
  standard_fit .alloc b (by intro h; cases h)

-- An allocation needs no separate owned cells. Check the full
-- equation from just the left contract, for any precise predicate.
example {Γ : Ctx sig} {k : sig.LTy} (L : LTyR (model ℕ) Γ k)
    (Q : Assn (model ℕ) Γ) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (v : Tm sig .pure Γ (.base .val)) (r : RTm (model ℕ) (.base .loc :: Γ) k .reg)
    (h : TypReg L (RTm.havoc Q (.op SEOp.alloc v r)) Q) :
    EqReg L (RTm.havoc Q (.op SEOp.alloc v r)) (.op SEOp.alloc v (RTm.havoc Q.wk r)) Q := by
  have pre : Q.Entails ((Q.star (((specs ℕ).sp SEOp.alloc).preAt v .unit)).star .top) := by
    change Q.Entails ((Q.star .emp).star .top)
    rw [SSA.Std.star_emp]
    exact fun _ p hp => ⟨p, SepAlg.emp, hp, Set.mem_univ _, SepAlg.join_emp p⟩
  have a := exchange_local (Sg := specs ℕ) (f := SEOp.alloc) equivariant noInvent Heap.w1
    (specs_valid SEOp.alloc) hq v .unit (fun _ => standard_fit .alloc _ (by intro h; cases h))
    (fun _ => LocalOutcomes.local_action Heap.w1 (LocalOutcomes.standard_i9 specs_valid) .alloc _ .unit) pre r
  exact (typed_agreement a).mpr (.inl h)

-- Releasing space and binding a fresh name are independent. Free
-- is unbound even though it fails the general exchange test.
example (a : ℕ) : ImplementationMaps.Unbound (mach ℕ) ⟨SEOp.free, a⟩ :=
  (standard_unbound .free a).mpr (by intro h; cases h)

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
