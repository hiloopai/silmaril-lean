module

public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Concurrent.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.ThreadLaws.Thms

/-!
# Which raw fork equations hold after the change to release safety?

Neel Krishnaswami states these fields in *ssa-v2*,
`lean/SSA/Conc/EqPoolGoals.lean` (L2). Silmaril's
`Silmaril.SSA.ThreadLaws` proves exchange and gives a counterexample
to unrestricted fork–join for the model at `80df7ea`. The new proofs
below transfer both results to `dc29232`. The step relation and
observations are the same. See `docs/ssa/guides/ssa-krishnaswami-revised.md`.
-/

public section

namespace SSA.Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The field `forkFork` of `PoolThreadLawsRev`. Neither child has a
locality or termination restriction. -/
theorem poolLaw_forkForkRev (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {X Z₁ Z₂ : Type} [Nominal 𝔸 X] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqTRev T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  (Silmaril.SSA.ThreadLaws.forkFork hE hW P₁ Q₁ P₂ Q₂ c₁ c₂ r).toRevised

end SSA.Ref

namespace Silmaril.SSA.RevisedForkLaws

open _root_.SSA Nom SepAlg ThreadLaws.Nested
open scoped ProdAlg

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- The nested parallel tree still satisfies the stronger safety test. -/
theorem safe_parallel (D : Finset ℤ) : Pool.SafeRetRev (Std.model ℤ).Mt T.sem D parallel emp :=
  (Machine.SafeDRev.iff_pinned Std.thr_precise).2 (ThreadLaws.Nested.safe_parallel D)

/-- So does the serial tree, on the same empty part. -/
theorem safe_serial (D : Finset ℤ) : Pool.SafeRetRev (Std.model ℤ).Mt T.sem D serial emp :=
  (Machine.SafeDRev.iff_pinned Std.thr_precise).2 (ThreadLaws.Nested.safe_serial D)

/-- The parallel pool can diverge in a still environment. The serial pool
cannot. Precision of the standard lock formulas preserves this distinction. -/
theorem not_forkJoin : ¬ Ref.PoolEqTRev T parallel serial :=
  fun h => ThreadLaws.Nested.not_forkJoin (Std.poolEqTRev_iff_pinned.mp h)

/-- The full raw law record is impossible in this model for every choice of
effects. This counterexample does not use a child denoted by a typed fork. -/
theorem not_poolThreadLaws (Es : Ref.EffSem (Std.model ℤ)) (𝓔 : Ref.CEffAlgRev T) :
    ¬ Ref.PoolThreadLawsRev T Es 𝓔 :=
  fun h => not_forkJoin (h.forkJoin emptyF emptyF nestedBody blocked)

end Silmaril.SSA.RevisedForkLaws
