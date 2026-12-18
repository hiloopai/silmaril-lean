module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step
import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Thms

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)

private def sample (ss : List Raw.Stmt) : Raw.Block :=
  { address := 4, types := [64], statements := ss, next := .const 64 5 }

private def agrees (ss : List Raw.Stmt) (g : Guest := {}) (m : Mode := .withMemory) : Bool :=
  let b := sample ss
  match execBlock m {} b g {}, PCode.walk {} (PCode.compile m b) ⟨g,{},[]⟩ with
  | .ok a,.ok b => decide (a = b)
  | .error a,.error b => decide (a = b)
  | _,_ => false

#guard agrees [.wrTmp 0 (.get offRAX 64), .put offRAX (.const 64 1),
  .put offRDX (.op "Iop_Sub64" [.get offRAX 64,.tmp 0])] {rax := 2^70}
#guard agrees [.store .le (.const 64 16) (.const 8 42),
  .put offRAX (.op "Iop_8Uto64" [.ite (.const 1 1)
    (.load .le 8 (.const 64 16)) (.load .le 8 (.const 64 16))])]
#guard agrees [.put offRAX (.ite (.const 1 1) (.const 64 7) (.tmp 8))]
#guard agrees [.put offRAX (.op "Iop_Shl64" [.const 64 1,.const 8 64])]
#guard agrees [.exit (.op "Iop_64to1" [.const 64 3]) 4 "Ijk_Boring" offRIP]
#guard agrees [.put offRAX (.ccall "amd64g_calculate_condition" 64
  [.const 64 condZ,.const 64 ccOpCopy,.const 64 64,.const 64 0,.const 64 0])]
#guard agrees [.store .be (.tmp 1) (.tmp 2)] {} .regOnly

#print axioms block_correct
#print axioms program_correct
#print axioms pcode_correct_of

private def returning : Raw.Block :=
  { address := 5, types := [64,64,64,64], next := .tmp 1, jumpKind := "Ijk_Ret",
    statements := [.mark 5 1 0,.wrTmp 0 (.get 48 64),.wrTmp 1 (.load .le 64 (.tmp 0)),
      .wrTmp 2 (.op "Iop_Add64" [.tmp 0,.const 64 8]),.put 48 (.tmp 2),
      .wrTmp 3 (.op "Iop_Sub64" [.tmp 2,.const 64 128]),.abiHint (.tmp 3) 128 (.tmp 1)] }

private def loop : Raw.Block := sample
  [.put offRAX (.op "Iop_Sub64" [.get offRAX 64,.const 64 1]),
   .exit (.op "Iop_CmpNE64" [.get offRAX 64,.const 64 0]) 4 "Ijk_Boring" offRIP]

#guard match PCode.execute (PCode.program .regOnly [loop,sample [],returning])
    {} 4 4 {rax := 3} {} with
  | .ok (g,_) => g.rax == 0 && g.rip == 5
  | _ => false

#guard match PCode.execute (PCode.program .regOnly [loop,returning]) {} 3 4 {rax := 3} {} with
  | .error .exhausted => true
  | _ => false
#print axioms pcode_block_correct
#print axioms pcode_correct
#print axioms body_correct
#print axioms same_image
#print axioms inverse_correct

#guard (PCode.checkedInverse .regOnly (fun _ => some [loop])
  (PCode.program .regOnly [loop])).isSome
#guard (PCode.checkedInverse .regOnly (fun _ => some [loop])
  (PCode.program .regOnly [returning])).isNone
#print axioms PCode.scalar_correct
#print axioms PCode.unique_write
#print axioms PCode.straight_walk

-- Complement exactly the low 64 bits, leaving the entire lazy flag tuple untouched.
#guard let g : Guest := {rax := 2^80 + 2^63, ccOp := 99, ccDep1 := 1, ccDep2 := 2, ccNdep := 3}
  let ss := [Raw.Stmt.put offRAX (.op "Iop_Not64" [.get offRAX 64])]
  agrees ss g && match execBlock .withMemory {} (sample ss) g {} with
    | .ok (.next 5 h s) => decide (h = {g with rax := 2^63-1, rip := 5} ∧ s = {})
    | _ => false

#guard [[], [(32,0)], [(64,0),(64,1)]].all fun vs =>
  match evalOp "Iop_Not64" vs with
  | .error (.unsupportedOp name arity) => name == "Iop_Not64" && arity == vs.length
  | _ => false
#guard agrees [.put offRAX (.op "Iop_Not64" [.const 32 0])]
#guard agrees [.put offRAX (.op "Iop_Not64" [.const 64 0,.tmp 9])]
