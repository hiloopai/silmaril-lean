module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Lifted

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
open Vex

-- Two adjacent writable words at 16 and 24 in the bounded codec layout.
private def layout : Codec.Layout := { buffer := 15, result := 24 }
private def start : Machine := ⟨{ rsp := 32, r9 := 99 }, {}, [99]⟩
private def sp := Slot.reg offRSP
private def push (k : Nat) : List Op :=
  [.INT_SUB sp (.slot sp) (.literal 8), .STORE (.slot sp) (.literal k)]
private def pop : List Op :=
  [.LOAD 0 (.slot sp), .INT_ADD sp (.slot sp) (.literal 8)]

private def nested : List (Code Terminal) :=
  [⟨0, [], push 1, .CALL 10 1⟩,
   ⟨10, [64], .COPY (.unique 0) (.literal 20) :: push 11, .CALLIND (.unique 0) 11⟩,
   ⟨20, [64], .COPY (.reg offRAX) (.literal 42) :: pop, .RETURN (.unique 0)⟩,
   ⟨11, [64], pop, .RETURN (.unique 0)⟩,
   ⟨1, [], [], .RETURN (.reg offR9)⟩]

private def observe (s : Machine) :=
  (s.guest.rip, s.guest.rsp, s.guest.rax, s.expected,
    s.memory.events.toList.map fun e => (e.kind, e.addr, e.value))

private def result := (99, 32, 42, ([] : List Nat),
  [(Codec.Kind.store, 24, 1), (.store, 16, 11), (.load, 16, 11), (.load, 24, 1)])

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nested_ok : (pexecute layout nested 5 start).map observe = .ok result := by
  cbv

private theorem nested_vex : (execute layout (nested.map (expand ∘ encode)) 5 start).map observe = .ok result := by
  rw [execute_encode]
  exact nested_ok

private def bare : Code Terminal := ⟨0, [], [], .CALL 10 1⟩

private theorem hint_only :
    (pstep layout bare start).map observe = .ok (10, 32, 0, [1,99], []) := by cbv

private theorem forged :
    pexecute layout [bare, ⟨10, [], [], .RETURN (.reg offR9)⟩] 2 start =
      .error (.mismatch 1 99) := by cbv

private theorem missing : pexecute layout [bare] 2 start = .error (.missingPC 10) := by cbv
private theorem duplicate : pexecute layout [bare,bare] 1 start =
    .error (.duplicatePC 0) := by cbv
private theorem fuel : pexecute layout [bare] 1 start = .error (.vex .exhausted) := by cbv
private theorem absent : step layout { (expand (encode bare)) with continuation := none } start =
    .error .metadata := by cbv
private theorem unread : pstep layout ⟨0, [64], [.LOAD 0 (.literal 24)], .RETURN (.unique 0)⟩ start =
    .error (.vex (.mem (.uninitialized 24))) := by cbv
private theorem underflow : pstep layout ⟨0, [], [], .RETURN (.reg offR9)⟩
    { start with expected := [] } = .error .emptyReturn := by cbv

private def conditional (v : Nat) : Block :=
  expand (encode ⟨0, [1],
    [.INT_EQUAL (.unique 0) (.slot (.reg offRAX)) (.literal v),
     .CBRANCH 7 0] ++ push 1, .CALL 10 1⟩)

private theorem taken : (step layout (conditional 0) start).map observe =
    .ok (7, 32, 0, [99], []) := by cbv

private theorem untaken : (step layout (conditional 1) start).map observe =
    .ok (10, 24, 0, [1,99], [(.store,24,1)]) := by cbv

private theorem reject_missing :
    decodeRaw { (expand (encode bare)) with continuation := none } = none := by cbv

private theorem reject_unknown :
    decodeRaw ⟨⟨0, [], [.opaque "unknown" ""], .const 64 1, "Ijk_Boring", offRIP⟩,
      none⟩ = none := by cbv

#print axioms decode_encode
#print axioms encode_decode
#print axioms step_encode
#print axioms execute_encode
#print axioms execute_decode
#print axioms step_decode
#print axioms normalize_expand
#print axioms expand_normalize
#print axioms raw_image
#print axioms program_image
#print axioms transfer_commit
#print axioms commit_call
#print axioms commit_return
#print axioms taken_exit
#print axioms commit_jump
#print axioms commit_empty
#print axioms step_raw
#print axioms execute_raw
#print axioms nested_ok
#print axioms nested_vex
#print axioms hint_only
#print axioms forged
#print axioms missing
#print axioms duplicate
#print axioms fuel
#print axioms absent
#print axioms unread
#print axioms underflow
#print axioms taken
#print axioms untaken
#print axioms reject_missing
#print axioms reject_unknown
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
