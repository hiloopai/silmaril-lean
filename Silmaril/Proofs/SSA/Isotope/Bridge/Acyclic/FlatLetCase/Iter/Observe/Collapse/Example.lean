module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Thms

/-! # Proofs: closed silent components after a visible request -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CollapseExample

open ForwardExample (QOp exitD)
open LambdaSSA.Region (packedExitType)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem oneG_closed : ClosedSilent oneG oneC := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · fin_cases c <;> simp_all
    rfl
  · fin_cases c <;> simp_all
    rfl

theorem twoG_closed : ClosedSilent twoG twoC :=
  ⟨fun c hc => by fin_cases c <;> simp_all <;> rfl, fun c hc => by fin_cases c <;> simp_all <;> rfl⟩

/-- **The flipping self-loop collapses to `spin`**, natively. -/
theorem oneG_small :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm oneG oneR)
      (graphTm oneSmall spinR) PE :=
  collapse_equiv' oneC oneτ 1 (fun k hk => by fin_cases k <;> simp_all) rfl oneG_closed oneW oneSmallW
    (fun k hk => by
      fin_cases k <;> simp_all
      rfl) rfl rfl

/-- **The two-row cycle collapses to `spin`**, natively. -/
theorem twoG_small :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm twoG twoR)
      (graphTm twoSmall spinR) PE :=
  collapse_equiv' twoC twoτ 1 (fun k hk => by fin_cases k <;> simp_all) rfl twoG_closed twoW twoSmallW
    (fun k hk => by
      fin_cases k <;> simp_all
      rfl) rfl rfl

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CollapseExample
