module

public import Silmaril.Calculi.SSABridge.Reflection.Coherence
public import Silmaril.Calculi.SSABridge.Equations.Thms
public import Silmaril.Calculi.SSABridge.Image.Thms
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Reflection

/-! # Full reflection for Neel Krishnaswami's λ_iter in native LetIter -/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope.LetIter.LocallyNameless AbortNormalization

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {a b : SSA.Tm S .imp Γ A}

/-- The full native abort-extended relation at the original signature.
No conditions on the terms, the intermediate types or the signature. -/
theorem toIter_eqv_iff :
    AbortEquiv false .nil (context Γ) (toIter a) (toIter b) (typeCode A) ↔ SSA.Eqv a b :=
  ⟨Proofs.Reflection.reflects, toIter_eqv⟩

/-- Once all empty eliminations explicitly sequence their inputs, the
historical relation preserves and reflects the source equations. -/
theorem sequenceAborts_eqv_iff :
    Equiv false .nil (context Γ)
      (sequenceAborts (toIter a)) (sequenceAborts (toIter b)) (typeCode A) ↔ SSA.Eqv a b :=
  (repaired_iff_sequenceAborts_exact (toIter_typed a) (toIter_typed b)).symm.trans toIter_eqv_iff

/-- A single indexed model suffices. -/
theorem toIter_termModel_iff :
    AbortEquiv false .nil (context Γ) (toIter a) (toIter b) (typeCode A) ↔
      (SSA.Syn.interp S).interp a = (SSA.Syn.interp S).interp b :=
  toIter_eqv_iff.trans SSA.Syn.interp_eq_iff.symm

/-- At pure endpoints the extended relation is exactly source value equality. -/
theorem toIter_pEqv_iff {v w : SSA.Tm S .pure Γ A} :
    AbortEquiv false .nil (context Γ) (toIter v) (toIter w) (typeCode A) ↔ SSA.PEqv v w := by
  simpa only [toIter_up, SSA.PEqv] using (toIter_eqv_iff (a := v.up) (b := w.up))

end Silmaril.Calculi.SSABridge
