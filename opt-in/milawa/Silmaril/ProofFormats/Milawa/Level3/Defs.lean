module

public import Silmaril.Logic.Milawa.Level3.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Dag.Defs

public section

namespace Silmaril.Milawa.Wire

def level3Method (name : String) : Except String Method :=
  if Level3.hasMethod name then pure (.unsupported name)
  else if Level3.dispatcher.contains name then throw s!"unimplemented Level 3 method {name}"
  else level2Method name

/-- Milawa's formula-list functions consume the cons prefix and ignore the
terminal atom. The outer generic-subset tuple is still exactly two fields. -/
private def decodeFormulaPrefix : Object → Except String (List Formula)
  | .cons head tail => return (← decodeFormula head) :: (← decodeFormulaPrefix tail)
  | _ => pure []

private def level3Head (extension : String → Except String Method) (tag : String) (raw : Object) :
    Except String (Method × Option Substitution × Level3.Extra) := do
  match Level3.variadic tag with
  | some .genericSubset =>
    let some [as, bs] := raw.properList | throw "generic subset requires an exact two-list tuple"
    return (.unsupported tag, none, .subset (← decodeFormulaPrefix as) (← decodeFormulaPrefix bs))
  | some .multiAssocExpansion =>
    return (.unsupported tag, none, .formulas (← decodeFormulaPrefix raw))
  | _ =>
    let (method, sigma) ← decodeAppealHead extension tag raw
    return (method, sigma, .none)

def readLevel3DagWith (extension : String → Except String Method)
    (text : String) (proofList : Bool) : Except String (Object × Level3.Proof) := do
  let (raw, dag, extras) ← readDagWithPayload (level3Head extension) text proofList
  return (raw, ⟨dag, extras⟩)

def readLevel3Dag := readLevel3DagWith level3Method

end Silmaril.Milawa.Wire
