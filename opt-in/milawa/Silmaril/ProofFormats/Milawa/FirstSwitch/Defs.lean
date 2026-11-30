module

public import Silmaril.Logic.Milawa.FirstSwitch.Defs
public import Silmaril.ProofFormats.Milawa.Admission.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Defs
public import Silmaril.ProofFormats.Milawa.Level2.Dag.Defs

public section

namespace Silmaril.Milawa.Wire

open FirstSwitch

/-- Read the original command and its independently scoped proof datum. -/
def readStagedCommand (root : System.FilePath) (line : String) : IO (Except String RawCommand) := do
  match readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (header, path) =>
    return (← readStagedProof root path).map fun proof => ⟨header, path, proof⟩

def switchName (raw : RawCommand) : Except String String :=
  match raw.header, raw.path, raw.proof with
  | .cons (.symbol "SWITCH") (.cons (.symbol name) (.symbol "NIL")), none, none => .ok name
  | _, _, _ => .error "invalid SWITCH command"

/-- Both VERIFY phases use the same codec so the active checker determines
the verdict on an appeal mentioning a Level 2 method. -/
def firstSwitchStep (state : State) (raw : RawCommand) : Except String State := do
  if raw.header.car == .symbol "SWITCH" then
    state.switch (← switchName raw)
  else
    let decodeProofs := if state.active = .level2 then decodeLevel2AppealList else decodeAppealList
    state.admit raw (← decodeStandaloneHistoryEventWith decodeLevel2Appeal decodeProofs raw.header raw.proof)

inductive Level2Command where
  | verify (raw : RawCommand) (statement : Formula) (dag : Level2.Dag)
  | define (definition : Admission.DefineEvent) (dag : Level2.Dag)

/-- Use a freshly decoded proof graph for the original standalone proof file. -/
def decodeLevel2Command (header : Object) (path proofText : String) : Except String Level2Command := do
  match header with
  | .cons (.symbol "VERIFY") (.cons (.symbol _) (.cons statement (.symbol "NIL"))) =>
    let (proof, dag) ← readLevel2Dag proofText false
    return .verify ⟨header, some path, some proof⟩ (← decodeFormula statement) dag
  | .cons (.symbol "DEFINE") _ =>
    let .define definition ← decodeStandaloneHistoryEvent header (some .nil)
      | throw "invalid standalone DEFINE"
    let (_, dag) ← readLevel2Dag proofText true
    return .define definition dag
  | _ => throw "unexpected standalone proof file"

def level2DagStep (state : State) (header : Object) (path proofText : String) : Except String State := do
  match ← decodeLevel2Command header path proofText with
  | .verify raw statement dag => state.admitDagVerify raw statement dag
  | .define definition dag => state.admitDagDefine definition dag

end Silmaril.Milawa.Wire
