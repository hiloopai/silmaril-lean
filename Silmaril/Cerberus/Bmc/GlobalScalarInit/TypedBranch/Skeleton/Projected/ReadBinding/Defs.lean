module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Check.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf

/-- Selected Event and scalar SSA applications from one projected execution.
Matching their syntax does not assert agreement of any model readout values. -/
structure ReadBinding (e : Execution) (r : Semantics.Read) where
  source : Source
  primitive : Readout
  payload : Readout
  sourceAt : e.source (Semantics.readEvent r).val = some source
  isRead : source.read = true
  eventTerm : matchesTree e.ast 39 source.event (Semantics.ev (Semantics.readEvent r)) = true
  guardTerm : matchesAst e source.guardTerm (guard source.eventRef) = true
  primitiveAt : e.readout (Semantics.readEvent r).val "primitive" = some primitive
  primitiveRef : primitive.term = source.primitive
  primitiveTerm : matchesAst e source.primitive (ua vint (Semantics.readValueName r)) = true
  payloadAt : e.readout (Semantics.readEvent r).val "payload" = some payload
  payloadTerm : matchesAst e payload.term (ExactRf.rval source.eventRef) = true

/-- Guard and return loads use the names from the actual Common rval clause,
not a selected numeral or any other row with the same scalar sort. -/
def bindRead (e : Execution) (r : Semantics.Read) : Option (ReadBinding e r) := do
  let i := (Semantics.readEvent r).val
  let ⟨s,hs⟩ ← (e.source i).attach
  let ⟨p,hp⟩ ← (e.readout i "primitive").attach
  let ⟨v,hv⟩ ← (e.readout i "payload").attach
  if h : s.read = true ∧ matchesTree e.ast 39 s.event (Semantics.ev (Semantics.readEvent r)) = true ∧
      matchesAst e s.guardTerm (guard s.eventRef) = true ∧ p.term = s.primitive ∧
      matchesAst e s.primitive (ua vint (Semantics.readValueName r)) = true ∧
      matchesAst e v.term (ExactRf.rval s.eventRef) = true then
    some ⟨s,p,v,hs,h.1,h.2.1,h.2.2.1,hp,h.2.2.2.1,h.2.2.2.2.1,hv,h.2.2.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
