module

public import Silmaril.SSA.Refinement.ThreadAxioms.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.Fml.Thms

/-!
# Two acquisitions in the standard interpreted model

Neel Krishnaswami's *ssa-v2*, concurrent refinement §4.3 (G4).
The region precondition below uses the standard lock assertion.
-/

@[expose] public section
noncomputable section

namespace SSA.Interpreted.Ref.ThreadAxioms.Halves

open _root_.SSA.Ref Nom SepAlg
open _root_.SSA.Std (sigD16)
open scoped Pointwise ProdAlg
open SC.Std (model thr BodyIn)

/-- Two lock variables. -/
abbrev vars : Ctx sigD16 := [.base .lck, .base .lck]

/-- Take the first lock, then the second, then exit with unit. -/
def left : CTm (thr ℕ) vars (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.acquire (.var (.s .z)) (.app .stoup .unit))

/-- Take the second lock first. -/
def right : CTm (thr ℕ) vars (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var (.s .z)) (.acquire (.var .z) (.app .stoup .unit))

/-- Both keys are distinct and the principal owns half of each.
The protected formula is empty. -/
def pre : CAssn (thr ℕ) vars :=
  let R : FmlIn (thr ℕ) vars := BodyIn.emp.fml 0
  let distinct : CAssn (thr ℕ) vars :=
    Assn.pure (fun γ => γ.2 ≠ γ.1.2) (fun π γ ne eq => ne (π.injective eq))
  distinct.and ((lockA (1 / 2) (by norm_num) (by norm_num) (.var .z) R).star
    (lockA (1 / 2) (by norm_num) (by norm_num) (.var (.s .z)) R))

/-- Partial correctness allows any resources on exit. -/
def post : LTyR (thr ℕ).parts vars (.arr .unit) := .arr .unit .top Fx.one

end SSA.Interpreted.Ref.ThreadAxioms.Halves
