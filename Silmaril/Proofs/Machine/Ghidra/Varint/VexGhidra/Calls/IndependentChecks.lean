module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.IndependentThms
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Checks

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent
open Vex

private def start : Machine := ⟨{ rsp := 40, r9 := 99 }, {}, [99]⟩
private def sp := Slot.reg offRSP
private def ax := Slot.reg offRAX

-- The inner link lives in RCX. The outer link is stored in memory.
-- A taken side exit must skip the overwrite and the invalid terminal.
private def program : List (Code Terminal) :=
  [⟨0, [], [.INT_SUB sp (.slot sp) (.literal 8), .STORE (.slot sp) (.literal 1)], .CALL 10 1⟩,
   ⟨10, [64], [.COPY (.reg offRCX) (.literal 11), .COPY (.unique 0) (.literal 20)],
     .CALLIND (.unique 0) 11⟩,
   ⟨20, [1], [.INT_SUB ax (.literal 0) (.literal 1),
     .INT_ADD ax (.slot ax) (.literal 2), .INT_EQUAL (.unique 0) (.slot ax) (.literal 1),
     .CBRANCH 21 0, .STORE (.slot sp) (.literal 99)], .RETURN (.unique 7)⟩,
   ⟨21, [], [], .RETURN (.reg offRCX)⟩,
   ⟨11, [64], [.LOAD 0 (.slot sp), .INT_ADD sp (.slot sp) (.literal 8)], .RETURN (.unique 0)⟩,
   ⟨1, [], [], .RETURN (.reg offR9)⟩]

private def observe (s : Machine) :=
  (s.guest.rip, s.guest.rsp, s.guest.rax, s.expected,
    s.memory.events.toList.map fun e => (e.kind,e.addr,e.value))

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nested : (Independent.execute {} program 6 start).map observe =
    .ok (99,40,1,[],[(.store,32,1),(.load,32,1)]) := by cbv

private theorem destination_first :
    Independent.step {} ⟨0, [], [.COPY (.unique 0) (.slot (.unique 1))], .BRANCH 1⟩ start =
      .error (.vex (.undeclaredTemp 0)) := by cbv

private theorem wrong_width :
    Independent.step {} ⟨0, [1], [.INT_EQUAL (.unique 0) (.literal 0) (.literal 0),
      .INT_ADD ax (.slot (.unique 0)) (.literal 1)], .BRANCH 1⟩ start =
      .error (.vex (.unsupportedOp "Iop_Add64" 2)) := by cbv

private theorem forged :
    Independent.step {} ⟨0, [], [], .RETURN ax⟩ start = .error (.mismatch 99 0) := by cbv

#print axioms step_eq
#print axioms execute_eq
#print axioms step_encoded
#print axioms execute_encoded
#print axioms step_decoded
#print axioms execute_decoded
#print axioms nested
#print axioms destination_first
#print axioms wrong_width
#print axioms forged

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent
