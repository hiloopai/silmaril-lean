module

public import Silmaril.Logic.Milawa.FirstSwitch.Defs
public import Silmaril.ProofFormats.Milawa.Admission.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Dag.Defs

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

/-- Use a freshly decoded proof graph for the original standalone proof file. -/
def level2DagStep (state : State) (header : Object) (path proofText : String) : Except String State := do
  match header with
  | .cons (.symbol "VERIFY") (.cons (.symbol _) (.cons statement (.symbol "NIL"))) =>
    let (proof, dag) ← readLevel2Dag proofText false
    state.admitDagVerify ⟨header, some path, some proof⟩ (← decodeFormula statement) dag
  | .cons (.symbol "DEFINE") _ =>
    let .define definition ← decodeStandaloneHistoryEvent header (some .nil)
      | throw "invalid standalone DEFINE"
    let (_, dag) ← readLevel2Dag proofText true
    state.admitDagDefine definition dag
  | _ => throw "unexpected standalone proof file"

end Silmaril.Milawa.Wire
