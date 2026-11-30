module

public import Silmaril.Logic.Milawa.FirstSwitch.Defs
public import Silmaril.ProofFormats.Milawa.Admission.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Defs

public section

namespace Silmaril.Milawa.Wire

open FirstSwitch

/-- Both VERIFY phases use the same codec so the active checker determines
the verdict on an appeal mentioning a Level 2 method. -/
def firstSwitchStep (state : State) (raw : RawCommand) : Except String State := do
  match raw.header, raw.path, raw.proof with
  | .cons (.symbol "SWITCH") (.cons (.symbol name) (.symbol "NIL")), none, none =>
    state.switch name
  | .cons (.symbol "SWITCH") _, _, _ => throw "invalid SWITCH command"
  | _, _, _ =>
    let decodeProofs := if state.active = .level2 then decodeLevel2AppealList else decodeAppealList
    state.admit raw (← decodeStandaloneHistoryEventWith decodeLevel2Appeal decodeProofs raw.header raw.proof)

end Silmaril.Milawa.Wire
