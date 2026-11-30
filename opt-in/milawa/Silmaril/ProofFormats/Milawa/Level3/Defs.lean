module

public import Silmaril.Logic.Milawa.Level3.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Dag.Defs

public section

namespace Silmaril.Milawa.Wire

def level3Method (name : String) : Except String Method :=
  if (Level3.findRule name).isSome then pure (.unsupported name)
  else if Level3.dispatcher.contains name then throw s!"unimplemented Level 3 method {name}"
  else level2Method name

def readLevel3Dag : String → Bool → Except String (Object × Level2.Dag) :=
  readDagWith level3Method

end Silmaril.Milawa.Wire
