module
import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Native
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Native
import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Thms

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec

private meta def agrees (xs : List Op) : Bool :=
  let code := [Instr.mk 0 1 xs, Instr.mk 1 1 linkage]
  let r : Regs := { rdi := 16, rsi := 32, rsp := 64, rax := 2^64-1, pf := 253 }
  match Native.invoke code {} 3 0 r {}, Codec.execute code {} 3 0 r {} with
  | some (.ok x), .ok y => decide (x = y)
  | some (.error x), .error y => decide (x = y)
  | _, _ => false

#guard agrees [.unary .COPY .EAX (.k 4 123), .unary .POPCOUNT .CF .RAX,
  .unary .INT_SEXT .RCX .PF, .unary .BOOL_NEGATE .ZF .AL, .CBRANCH 0 .ZF]
#guard agrees [.STORE_RAM .RDI .PF, .LOAD_RAM (.u 8 1) .RDI,
  .unary .INT_ZEXT .RAX (.u 8 1)]
#guard agrees [.LOAD_RAM .CF .RDI]
#guard agrees [.BRANCH 0]
#guard agrees [.CBRANCH 42 .PF]
#guard (Native.translate ⟨0,1,[.unary .COPY .RAX (.u 0 8)]⟩).isNone

private meta def operators : List Binary :=
  [.INT_ADD, .INT_SUB, .INT_MULT, .INT_AND, .INT_OR, .INT_XOR, .INT_RIGHT, .INT_LEFT,
   .INT_EQUAL, .INT_NOTEQUAL, .INT_LESS, .INT_SLESS, .INT_CARRY, .INT_SCARRY,
   .INT_SBORROW, .BOOL_OR]

#guard operators.all fun p => [1,4,8].all fun n =>
  let d := if p.widths 1 n n then Varnode.OF else if n == 4 then .EAX else .RAX
  let values := [0,1,8*n,modulus n / 2,modulus n - 1]
  !(p.widths d.size n n) || values.all fun x => values.all fun y =>
    agrees [.binary p d (.k n x) (.k n y)]

#print axioms program
#print axioms roundTrip
#print axioms recoverCode
#print axioms recover_sound

-- Store width precedes address bounds, but earlier accesses retain priority.
#guard agrees [.STORE_RAM .RDI .EAX]
#guard agrees [.STORE_RAM (.k 8 999) (.k 4 1)]
#guard agrees [.LOAD_RAM .CF .RDI, .STORE_RAM .RDI .EAX]
#guard agrees [.unary .COPY (.u 8 4) .EAX, .STORE_RAM .RDI (.u 8 4)]
#guard agrees [.STORE_RAM .RDI .RAX, .LOAD_RAM .CF .RDI]
#guard agrees [.STORE_RAM (.k 8 999) .RAX]
#guard agrees [.LOAD_RAM .CF (.k 8 999)]
#guard (Native.translate ⟨0,1,[.STORE_RAM .RDI (.k 2 1)]⟩).isNone

#print axioms negate_xor
#print axioms negate_rax
