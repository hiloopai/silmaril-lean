module

public import Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm

open Standard Object X86Run.Status.Environment

theorem atom_equation (x : Object) :
    atom x = eval Source.atomFormals Source.atom (by decide) (fun _ => x) := by cases x <;> rfl

theorem endp_equation (x : Object) :
    atom x = eval Source.endpFormals Source.endp (by decide) (fun _ => x) := rfl

theorem not_equation (x : Object) :
    x.logicalNot = eval Source.notFormals Source.not (by decide) (fun _ => x) :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm.not_equation x

theorem null_equation (x : Object) :
    x.logicalNot = eval Source.nullFormals Source.null (by decide) (fun _ => x) := rfl

theorem eq_equation (x y : Object) :
    x.equal y = eval Source.eqFormals Source.eq (by decide) ![x, y] := rfl

theorem assocEqual_equation (key array : Object) :
    assocEqual key array = eval Source.assocEqualFormals Source.assocEqual (by decide) ![key, array] :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm.assocEqual_equation key array

theorem assocKeyword_equation (key array : Object) :
    assocKeyword key array = eval Source.assocKeywordFormals Source.assocKeyword (by decide) ![key, array] :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm.assocKeyword_equation key array

theorem header_equation (name array : Object) :
    header name array = eval Source.headerFormals Source.header (by decide) ![name, array] := rfl

theorem default_equation (name array : Object) :
    arrayDefault name array = eval Source.defaultFormals Source.default (by decide) ![name, array] := rfl

theorem aref1_equation (name array index : Object) :
    aref1 name array index = eval Source.aref1Formals Source.aref1 (by decide) ![name, array, index] :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm.aref1_equation name array index

set_option maxRecDepth 2048 in
theorem mode64_equation (opcode : Object) :
    mode64 opcode = eval Source.mode64Formals Source.mode64 (by decide +kernel) (fun _ => opcode) := rfl

set_option maxRecDepth 2048 in
theorem mode32_equation (opcode : Object) :
    mode32 opcode = eval Source.mode32Formals Source.mode32 (by decide +kernel) (fun _ => opcode) := rfl

theorem query_equation (mode opcode : Object) :
    query mode opcode = eval Source.queryFormals Source.query (by decide) ![mode, opcode] :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm.query_equation mode opcode

theorem query_of_missing (mode opcode : Object) (h : byteIndex opcode = false) :
    query mode opcode = missingOpcode :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm.query_of_missing mode opcode h

theorem missingOpcode_truthy : missingOpcode ≠ nil := by decide

end Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm
