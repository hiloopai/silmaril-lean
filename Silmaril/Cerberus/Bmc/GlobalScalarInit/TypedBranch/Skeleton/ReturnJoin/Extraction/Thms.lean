module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction.Defs
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction

open Silmaril.Cerberus.Bmc
open GenericExtraction
open Cat ConcreteRC11 Preexec PreexecCat
open ExactRf.Semantics

/-- A same-iteration return readout can be attached to the existing generic
execution only after the candidate/report extraction succeeded. The report and
candidate parameters remain explicit, so this is a checked join rather than a
caller-supplied result constant. -/
theorem join_checked {σ : Type} (p : Preexecution σ) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (report : Report (ids p).length)
    (view : ExecutionView)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report))
    (he : GenericExtraction.extract p v c display = .ok (.execution view))
    (valuation : ReturnJoin.Valuation) (slice : ReturnJoin.Slice) (value : Value)
    (hvalue : ReturnJoin.eval valuation slice slice.original = some value)
    (rv : ReturnValue) (hdecode : ReturnValue.ofValue value = some rv) :
    join view report value = some
      { execution := view
        report := report
        returned := rv } ∧
      ConcreteRC11.run p v c display = .ok (.checked report) ∧
      GenericExtraction.extract p v c display = .ok (.execution view) ∧
      ReturnJoin.eval valuation slice slice.original = some value := by
  simp [join, hdecode, hr, he, hvalue]

/-- The wrapper rejects a wrong constructor/value readout. -/
theorem join_wrong_value {n : Nat} (view : ExecutionView) (report : Report n) :
    join view report (.int 23) = none := by
  rfl

theorem join_specified_23 {σ : Type} (p : Preexecution σ) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (report : Report (ids p).length)
    (view : ExecutionView)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report))
    (he : GenericExtraction.extract p v c display = .ok (.execution view))
    (valuation : ReturnJoin.Valuation) (slice : ReturnJoin.Slice)
    (hvalue : ReturnJoin.eval valuation slice slice.original =
      some (.loadedInt (.specified 23))) :
    join view report (.loadedInt (.specified 23)) = some
      { execution := view
        report := report
        returned := .specifiedInt 23 } := by
  have h := join_checked p v c display report view hr he valuation slice
    (.loadedInt (.specified 23)) hvalue (.specifiedInt 23) rfl
  exact h.1

theorem join_specified_23_of_selected {σ : Type} (p : Preexecution σ) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (report : Report (ids p).length)
    (view : ExecutionView)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report))
    (he : GenericExtraction.extract p v c display = .ok (.execution view))
    (valuation : ReturnJoin.Valuation) (slice : ReturnJoin.Slice)
    (core : ReturnJoin.Core slice) (selected : CatSource.Semantics.Selected valuation)
    (lo : valuation.rf.guard.int (GuardBinding.Semantics.Decision.wireName
      GuardBinding.Semantics.Decision.minName) ≤ 23)
    (hi : 23 ≤ valuation.rf.guard.int (GuardBinding.Semantics.Decision.wireName
      GuardBinding.Semantics.Decision.maxName))
    (load : ReturnJoin.eval valuation slice core.load.installed = some (.bool true))
    (unpack : ReturnJoin.eval valuation slice core.destruct.installed = some (.bool true))
    (bind : ReturnJoin.eval valuation slice core.binding.installed = some (.bool true)) :
    join view report (.loadedInt (.specified 23)) = some
      { execution := view
        report := report
        returned := .specifiedInt 23 } := by
  exact join_specified_23 p v c display report view hr he valuation slice
    (ReturnJoin.original_of_selected valuation slice core selected lo hi load unpack bind)

theorem specified_return_ne {n : Nat} (view : ExecutionView) (report : Report n) :
    join view report (.loadedInt (.specified 23)) ≠
      join view report (.loadedInt (.specified 31)) := by
  simp [join, ReturnValue.ofValue]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Extraction
