module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Thms
public meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Flat
public meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Graph

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Checks
open Vex

private def init : Calls.Machine := ⟨{rsp := 40}, {}, [99]⟩
private def lit := Raw.Expr.const 64
private def sp := Raw.Expr.get offRSP 64
private def add (x y : Raw.Expr) := Raw.Expr.op "Iop_Add64" [x,y]
private def unknown := Raw.Expr.ccall "not_a_registered_helper" 64 [lit 5]

-- A direct outer call, an expression-valued inner call and two computed returns.
-- Take the side exit after the store, bypassing an unknown helper and bad metadata.
private def mixed : List Calls.Block :=
  [⟨⟨0,[],[.mark 0 1 0, .put offRSP (.op "Iop_Sub64" [sp,lit 8]),
            .store .le sp (lit 1)], lit 10, "Ijk_Call",offRIP⟩,some 1⟩,
   ⟨⟨10,[64],[.wrTmp 0 (add (lit 3) (lit 4)), .put offR9 (lit 11)],
         add (.tmp 0) (lit 13), "Ijk_Call",offRIP⟩,some 11⟩,
   ⟨⟨20,[],[.store .le (lit 16) (.const 8 42),
         .exit (.op "Iop_CmpEQ8" [.load .le 8 (lit 16),.const 8 42]) 21 "Ijk_Boring" offRIP,
         .put offRAX unknown], unknown,"unknown kind",offRIP⟩,none⟩,
   ⟨⟨21,[],[.put offRAX (.ite (.const 1 0) (lit 17)
        (.op "Iop_8Uto64" [.load .le 8 (lit 16)]))],
        add (.get offR9 64) (lit 0),"Ijk_Ret",offRIP⟩,none⟩,
   ⟨⟨11,[64],[.wrTmp 0 (.load .le 64 sp),.put offRSP (add sp (lit 8)),
        .abiHint unknown 128 unknown],.tmp 0,"Ijk_Ret",offRIP⟩,none⟩,
   ⟨⟨1,[],[],lit 99,"Ijk_Ret",offRIP⟩,none⟩]

private def observe (s : Calls.Machine) :=
  (s.guest.rip,s.guest.rsp,s.guest.rax,s.expected,
    s.memory.events.toList.map fun e => (e.kind,e.addr,e.size,e.value))

private def result := (99,40,42,([] : List Nat),
  [(Codec.Kind.store,32,8,1),(.store,16,1,42),(.load,16,1,42),(.load,16,1,42),(.load,32,8,1)])

private def sample (a : Raw.Expr) : Calls.Block :=
  ⟨⟨0,[],[],a,"Ijk_Ret",offRIP⟩,none⟩

private def fails (b : Calls.Block) (fault : Calls.Error) : Bool :=
  match step {} (compile b) init with
  | .error e => e == fault
  | .ok _ => false

#guard ((execute {} (toPCode mixed) 6 init).toOption.map observe) == some result
#guard fails (sample unknown) (.vex (.unsupportedCCall "not_a_registered_helper" 64 1))
#guard fails (sample (.ccall "unknown" 64 [.tmp 42])) (.vex (.undefinedTemp 42))
#guard fails (sample (.ite (.const 1 1) (lit 99) unknown))
  (.vex (.unsupportedCCall "not_a_registered_helper" 64 1))
#guard fails (sample (.op "Iop_Shl64" [lit 1,.const 8 64])) (.vex (.shiftOutOfRange 64 64))
#guard fails (sample (.load .le 64 sp)) (.vex (.badWidth 64))
#guard fails (sample (lit 77)) (.mismatch 99 77)
#guard fails {sample unknown with continuation := some 1} .metadata
#guard fails (sample (.const 8 99)) (.vex .badNext)
#guard ((toPCode mixed).map fun b => (b.ops.map (fun i => (raw i).opcode)).getLast?) ==
  [some "CALL", some "CALLIND", some "CALLOTHER", some "RETURN", some "RETURN", some "RETURN"]

private def programFault (bs : List Calls.Block) (n : Nat) (expected : Calls.Error) :=
  match execute {} (toPCode bs) n init with
  | .error e => e == expected
  | .ok _ => false

#guard programFault [] 1 (.missingPC 0)
#guard programFault (mixed ++ mixed) 1 (.duplicatePC 0)
#guard programFault mixed 5 (.vex .exhausted)
#guard fails ⟨⟨0,[64],[.wrTmp 0 (.load .le 64 (lit 32))],.tmp 0,"Ijk_Ret",offRIP⟩,none⟩
  (.vex (.mem (.uninitialized 32)))
#guard fails ⟨⟨0,[8],[.wrTmp 0 (.load .le 64 unknown)],.tmp 0,"Ijk_Ret",offRIP⟩,none⟩
  (.vex (.typeMismatch 8 64))
#guard fails (sample (.ccall "amd64g_calculate_condition" 64
  [lit 999, lit 0, lit 0, lit 0, lit 0])) (.vex (.unsupportedCondCode 999))

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem nested : (execute {} (toPCode mixed) 6 init).map observe = .ok result := by
  rw [execute_correct]
  cbv

private theorem unknown_fault : step {} (compile (sample unknown)) init =
    .error (.vex (.unsupportedCCall "not_a_registered_helper" 64 1)) := by
  rw [step_correct]
  cbv

private theorem erasure : ∃ a b : Calls.Block, a ≠ b ∧ compile a = compile b := by
  let a := sample (lit 99)
  let b := { a with raw := { a.raw with statements := [.abiHint unknown 128 unknown] } }
  refine ⟨a,b,?_,rfl⟩
  intro h
  have := congrArg (fun x : Calls.Block => x.raw.statements.length) h
  contradiction

-- Evaluate the reconstructed graph independently of the equality proof.
#guard ((Graph.execute {} (Graph.roundTrip mixed) 6 init).toOption.map observe) == some result
#guard match Graph.execute {} (Graph.roundTrip [sample unknown]) 1 init with
  | .error (.vex (.unsupportedCCall "not_a_registered_helper" 64 1)) => true
  | _ => false

private theorem nested_roundTrip : (Graph.execute {} (Graph.roundTrip mixed) 6 init).map observe =
    .ok result := by
  rw [Graph.roundTrip, graph_correct]
  exact nested

#print axioms graph_step
#print axioms graph_correct
#print axioms roundTrip_correct
#print axioms nested_roundTrip
#print axioms step_correct
#print axioms execute_correct
#print axioms normalized_correct
#print axioms same_image
#print axioms forward_append
#print axioms reverse_append
#print axioms reverse_correct
#print axioms decode_toVex
#print axioms toVex_decode
#print axioms nested
#print axioms unknown_fault
#print axioms erasure

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Checks
