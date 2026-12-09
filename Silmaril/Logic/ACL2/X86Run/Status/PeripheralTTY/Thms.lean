module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralTTY

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY

open Standard Object

theorem input_equation (state : Object) :
    input state = eval Source.inputFormals Source.input (by decide) (fun _ => state) := rfl

theorem inputA_equation (state : Object) :
    input state = eval Source.inputAFormals Source.inputA (by decide) (fun _ => state) := rfl

theorem output_equation (state : Object) :
    output state = eval Source.outputFormals Source.output (by decide) (fun _ => state) := rfl

theorem outputA_equation (state : Object) :
    output state = eval Source.outputAFormals Source.outputA (by decide) (fun _ => state) := rfl

theorem setInput_equation (value state : Object) :
    setBuffer inputKey value state =
      eval Source.setInputFormals Source.setInput (by decide) ![value, state] := rfl

theorem setInputA_equation (value state : Object) :
    setBuffer inputKey value state =
      eval Source.setInputAFormals Source.setInputA (by decide) ![value, state] := rfl

theorem setOutput_equation (value state : Object) :
    setBuffer outputKey value state =
      eval Source.setOutputFormals Source.setOutput (by decide) ![value, state] := rfl

theorem setOutputA_equation (value state : Object) :
    setBuffer outputKey value state =
      eval Source.setOutputAFormals Source.setOutputA (by decide) ![value, state] := rfl

theorem inputFix_equation (value : Object) :
    selectedFix inputKey value =
      eval Source.inputFixFormals Source.inputFix (by decide) (fun _ => value) := rfl

theorem outputFix_equation (value : Object) :
    selectedFix outputKey value =
      eval Source.outputFixFormals Source.outputFix (by decide) (fun _ => value) := rfl

theorem bufferFix_equation (value : Object) :
    bufferFix value = eval Source.bufferFixFormals Source.bufferFix (by decide) (fun _ => value) :=
  Proofs.Logic.ACL2.X86Run.Status.PeripheralTTY.bufferFix_equation value

theorem read_equation (state : Object) :
    read state = eval Source.readFormals Source.read (by decide) (fun _ => state) :=
  Proofs.Logic.ACL2.X86Run.Status.PeripheralTTY.read_equation state

theorem write_equation (byte state : Object) :
    write byte state = eval Source.writeFormals Source.write (by decide) ![byte, state] := rfl

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY
