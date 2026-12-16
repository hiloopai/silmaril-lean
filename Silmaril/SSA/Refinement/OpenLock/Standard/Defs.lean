module

public import Silmaril.SSA.Refinement.OpenLock.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.UnitPred.Thms

/-!
# Standard-model programs and resources for G4

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §§4.3, 4.9
and `lean/SSA/SC/Std/UnitPred.lean` at `a2ebf544f396e3308a97fe978015623e04822480`.
The two-lock programs below use the public term constructors. For N1 we
use the existing regions, assertion, lock formula and observation resource.
-/

@[expose] public section

namespace SSA.Refinement.OpenLock.Standard

open Nom SepAlg Pool Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The two lock variables, with ℓ at index zero. -/
def locks (ℓ m : A) : (modelD16 A).env [Ty.base SBase.lck, Ty.base SBase.lck] :=
  ((PUnit.unit, m), ℓ)

/-- Acquire ℓ, acquire m, exit with unit. -/
def forward : CTm9BA (thrD16 A) [Ty.base SBase.lck, Ty.base SBase.lck]
    (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.acquire (.var (.s .z)) (.app .stoup .unit))

/-- Acquire m, acquire ℓ, exit with unit. -/
def backward : CTm9BA (thrD16 A) [Ty.base SBase.lck, Ty.base SBase.lck]
    (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var (.s .z)) (.acquire (.var .z) (.app .stoup .unit))

/-- The common invariant for the two-lock test. -/
def emptyInv (A : Type) : Fml A := ⟨.emp, 0⟩

/-- Valuations for the two existing N1 regions. -/
abbrev Inputs (A : Type) [DecidableEq A] [Infinite A] :=
  (modelD16 A).env [Ty.base SBase.lck, Ty.base SBase.loc]

/-- N1 protects a cell of arbitrary value at the location from the valuation. -/
def invariant (γ : Inputs A) : Fml A := lockRD16.wk.at γ

/-- N1's concrete local resource, including the observation at level one. -/
def resource (γ : Inputs A) : LPart A (Heap A) (Fml A) :=
  (shares (Heap A) {γ.2} ∅ (invariant γ), Obs.obs ((1 : ℕ) : WithTop ℕ) ∅)

end

end SSA.Refinement.OpenLock.Standard
