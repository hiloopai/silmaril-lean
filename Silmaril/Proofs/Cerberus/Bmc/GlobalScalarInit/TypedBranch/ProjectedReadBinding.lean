module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf Semantics
open WritePayload.Semantics (LoadedTy)
open GuardBinding.Semantics.Decision (wireName)

private theorem ev_value (v : Valuation) (a : MemoryAssertions.Capture) (r : Read) :
    evalTree v a 39 (ev (readEvent r)) = some (.event (readEvent r).val) := by
  change apply v "constructor" (wireName (PointerSupport.eventName (readEvent r).val))
    ExactRf.event [] = some (.event (readEvent r).val)
  simp [apply,PointerSupport.Semantics.eventIdExact _ (readEvent r).isLt]

theorem readBindingProof {e : Execution} {r : Read} (b : ReadBinding e r)
    (v : Valuation) (h : v.rval (readEvent r).val = LoadedTy.int (primitive v r)) :
    eval v e.ast 40 b.source.guardTerm = some (.bool (v.act (readEvent r).val)) ∧
    eval v e.ast 40 b.primitive.term = some (.loadedInt (primitive v r)) ∧
    eval v e.ast 40 b.payload.term = some (.loaded (LoadedTy.int (primitive v r))) := by
  have event := (evalMatched v e.ast 39 _ _ b.eventTerm).trans (ev_value v e.ast r)
  have guard := evalMatched v e.ast 40 _ _ b.guardTerm
  have rval := evalMatched v e.ast 40 _ _ b.payloadTerm
  refine ⟨guard.trans ?_, ?_, rval.trans ?_⟩
  · simp only [ExactRf.guard, ua, app, evalTreeWith, Source.eventRef, List.mapM_cons, List.mapM_nil,
      event, bind, Option.bind, pure]
    rfl
  · rw [b.primitiveRef, evalMatched v e.ast 40 _ _ b.primitiveTerm]
    change apply v "uninterpreted" (wireName (readValueName r)) vint [] = _
    simp (config := { decide := true }) [apply, primitive, vint, ptr,
      PointerSupport.vint, PointerSupport.ptr, PointerSupport.datatype, wireName]
  · simp only [ExactRf.rval, ua, app, evalTreeWith, Source.eventRef, List.mapM_cons, List.mapM_nil,
      event, bind, Option.bind, pure]
    change some (Value.loaded (v.rval (readEvent r).val)) = _
    rw [h]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
