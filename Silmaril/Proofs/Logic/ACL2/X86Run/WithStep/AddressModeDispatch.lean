module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

attribute [local irreducible] Object.less visible

private theorem one_ne_zero : integer 1 ≠ integer 0 := by decide
private theorem one_ne_two : integer 1 ≠ integer 2 := by decide
private theorem two_ne_one : integer 2 ≠ integer 1 := by decide

theorem dispatch_equation (mode segment state wide compatibility : Object) :
    dispatch mode segment state wide compatibility =
      eval Source.dispatchFormals Source.dispatch (by decide)
        ![mode, segment, state, wide, compatibility] := by
  change dispatch mode segment state wide compatibility =
    if mode.eql (integer 0) = nil then
      if mode.eql (integer 1) = nil then ofList [ofList [unimplementedTag, mode], integer 0]
      else if (if (segment.equal (integer 1)).logicalNot = nil then nil
        else if (segment.equal (integer 2)).logicalNot = nil then nil
        else (visible segment state).less (integer 4)) = nil then compatibility
      else ofList [ofList [nullTag, segment], integer 0]
    else wide
  by_cases long : mode = integer 0
  · simp [dispatch, eql, Object.equal, ofBool, long]
  by_cases compat : mode = integer 1
  · by_cases cs : segment = integer 1 <;> by_cases ss : segment = integer 2 <;>
      by_cases small : (visible segment state).less (integer 4) = nil <;>
      simp [dispatch, nullSelector, eql, logicalNot, Object.equal, ofBool,
        compat, cs, ss, small, one_ne_zero, one_ne_two, two_ne_one]
  · simp [dispatch, eql, Object.equal, ofBool, long, compat]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AddressModeDispatch
