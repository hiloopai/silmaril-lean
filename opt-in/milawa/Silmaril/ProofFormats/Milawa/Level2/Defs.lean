module

public import Silmaril.Logic.Milawa.Level2.Defs
public import Silmaril.ProofFormats.Milawa.Defs

public section

namespace Silmaril.Milawa.Wire

private def level2Method (name : String) : Except String Method :=
  if (Level2.findRule name).isSome then pure (.unsupported name)
  else throw s!"unsupported appeal method {name}"

/-- The Level 1 grammar with exactly the additional pinned Level 2 tags. -/
def decodeLevel2Appeal : Object → Except String Appeal := decodeAppealWith level2Method

def decodeLevel2AppealList : Object → Except String (List Appeal) :=
  decodeAppealListWith level2Method

/-- An explicit opt-in codec for a caller's frozen staged profile. -/
def level2Syntax : Staged.Syntax := stagedSyntaxWith level2Method

end Silmaril.Milawa.Wire
