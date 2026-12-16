module

public import Silmaril.Calculi.SSABridge.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Coherence

/-!
# Typing coherence for Neel Krishnaswami's λ_iter

New Silmaril proofs. The native positional code can erase types at
internal binders, injections and loop states. At a fixed input and
output type these choices do not affect the indexed interpretation.
-/

public section

namespace Silmaril.Calculi.SSABridge

open CategoryTheory

universe u v w

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty}

/-- Interpretation is independent even of the two effect judgments. -/
theorem interp_eq_of_code_eq {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    [SSA.Distributive V] {K : SSA.IndexedElgotFreyd.{w} V} (I : SSA.Interp S K)
    {ε η : SSA.Eff} {a : SSA.Tm S ε Γ A} {b : SSA.Tm S η Γ A}
    (h : toIter a = toIter b) : I.interp a = I.interp b :=
  Proofs.Reflection.interp_eq_of_code_eq I h

/-- The term model turns typing coherence into an original source derivation. -/
theorem eqv_of_code_eq {a b : SSA.Tm S .imp Γ A} (h : toIter a = toIter b) : SSA.Eqv a b :=
  SSA.Syn.interp_eq_iff.mp (interp_eq_of_code_eq (SSA.Syn.interp S) h)

end Silmaril.Calculi.SSABridge
