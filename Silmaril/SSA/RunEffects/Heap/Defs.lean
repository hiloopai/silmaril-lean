module

public import Silmaril.SSA.RunEffects.Acquire.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.ExampleLock.Thms

/-!
# Acquire the lock guarding a heap cell

Example extending Neel Krishnaswami's `lockR` in `lean/SSA/SC/Std/ExampleLock.lean`.
The returned part owns the heap cell, the held share and an updated obligation token.
-/

@[expose] public noncomputable section

namespace SSA.RunEffects.Example

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open Nom SepAlg
open SSA.Std (SBase sigD16 half_pos' half_le_one)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

abbrev context : Ctx sigD16 := [Ty.base SBase.lck, Ty.base SBase.loc]

/-- The same code at every fraction. -/
def takeLock : CTm (thr A) context (Comp.all _) (.arr .unit) .reg :=
  .acquire (.var .z) (.app .stoup .unit)

variable (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1)

def before : CAssn (thr A) context :=
  ((Designated.Ref.obsA (thr A) context 1 ∅).star
    (lockA x hx hx' (.var .z) lockR.wk)).star Assn.emp

def held : CAssn (thr A) context :=
  (((Designated.Ref.obsA (thr A) context 1 (insert (lockR (𝔸 := A)).lv ∅)).star lockR.wk.assn).star
    (heldA x hx hx' (.var .z) lockR.wk)).star Assn.emp

def after : LTyR (thr A).parts context (.arr .unit) :=
  .arr .unit (held x hx hx').wk Fx.one

end SSA.RunEffects.Example
