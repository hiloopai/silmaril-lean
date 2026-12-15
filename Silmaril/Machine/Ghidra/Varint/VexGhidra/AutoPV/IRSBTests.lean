module
import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.IRSBThms
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.IRSB

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.IRSB
open Codec

private meta def check (xs : List Op) : Bool :=
  let pc := 2^80
  let code := [Instr.mk pc 23 xs, Instr.mk pc 0 [], Instr.mk (pc+23) 0 linkage]
  let bs := code.map translate
  let r : Regs := { rdi := 16, rsi := 32, rsp := 64, rax := 2^90, cf := 512 }
  decide (bs.mapM reverse = some code) &&
    match IRSB.execute bs {} 4 pc r {}, Codec.execute code {} 4 pc r {} with
    | .ok a, .ok b => decide (a = b)
    | .error a, .error b => decide (a = b)
    | _, _ => false

#guard check [.binary .INT_ADD .EAX .EAX (.k 4 7), .STORE_RAM .RDI .AL,
  .LOAD_RAM (.u 16 1) .RDI, .unary .INT_ZEXT .RDX (.u 16 1),
  .binary .INT_LESS .ZF .RDX .RAX, .CBRANCH (2^80+23) .ZF]
#guard check [.unary .COPY .PF .CF, .CBRANCH (2^80) .PF]
#guard check [.LOAD_RAM .CF .RDI, .RETURN .RIP]
#guard check [.BRANCH 4, .RETURN (.k 0 42), .CBRANCH 9 .CF]
#guard check [.unary .COPY (.k 8 17) .RAX]
#guard check [.unary .COPY .RAX (.u 17 8)]
#guard check [.binary .INT_LEFT (.u 0 0) (.k 0 42) .RAX]
#guard (reverse { translate ⟨0,1,[]⟩ with next := .const 64 9 }).isNone
#guard (reverse { translate ⟨0,1,[.unary .COPY .RAX .RDI]⟩ with types := [65] }).isNone

#print axioms program
#print axioms reverseCode
#print axioms reverseCode_sound
#print axioms reverseProgram
#print axioms standard_ok
#guard check [.unary .INT_SEXT .RDX .CF]
#print axioms widening_ok
#print axioms intermediateProgram

-- Ordinary stock next need not be the ABI's canonical fallthrough.
#guard (reverse { address := 0, types := [], statements := [.mark 0 2 0],
                  next := .const 64 5 }).isNone
