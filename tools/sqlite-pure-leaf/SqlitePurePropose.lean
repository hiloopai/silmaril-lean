module

import Lean.Data.Json
import Silmaril.X86.PureLeaf.Defs

open Lean (Json toJson)
open Silmaril.X86 (Byte Reg)
open Silmaril.X86.Ext (Instr decode)
open Silmaril.X86.PureLeaf

private def readObject (input : String) : Except String FunctionObject := do
  let json ← Json.parse input
  let abi ← json.getObjValAs? String "abi"
  if abi != "sysv64" then throw "unsupported ABI"
  let relocations ← json.getObjValAs? (List Nat) "relocationOffsets"
  if !relocations.isEmpty then throw "relocations are unsupported"
  let base ← json.getObjValAs? Nat "base"
  let offset ← json.getObjValAs? Nat "entryOffset"
  let raw ← json.getObjValAs? (List Nat) "bytes"
  if offset ≥ raw.length then throw "entry offset is outside the span"
  let bytes ← raw.mapM fun n =>
    if n < 256 then pure (BitVec.ofNat 8 n : Byte) else throw "byte is out of range"
  return ⟨⟨base, bytes⟩, offset, .sysv64, relocations⟩

private def lowerOp : Instr → Option Op
  | .movI32 .rax value => some (.set (.constant value))
  | .lea .d .rax addr =>
    if addr.base = .reg .rdi ∧ addr.index = none then some (.set (.addArg addr.disp))
    else none
  | .aluI8 .d .and (.reg .rax) mask => some (.andMask mask)
  | .alu .d .xor (.reg .rax) .rax | .aluR .d .xor .rax (.reg .rax) =>
    some (.set .zeroWithFlags)
  | _ => none

private def writeReg : Reg → Option WriteReg32
  | .rax => some .eax
  | .rcx => some .ecx
  | .rdx => some .edx
  | _ => none

private def lowerRegisters : Instr → Option RegisterOp
  | .movI32 dst value => (writeReg dst).map (.move32 · value)
  | .alu .d .xor (.reg dst) src | .aluR .d .xor dst (.reg src) =>
    if dst = src then (writeReg dst).map .zero32 else none
  | .aluI8 .d .cmp (.reg src) imm => some (.cmpImm8 src imm)
  | .cmov .d .ge dst (.reg src) => (writeReg dst).map (.selectGe32 · src)
  | .movabs .rax value => some (.moveRax64 value)
  | .alu .q .cmp (.reg left) right => some (.cmpReg64 left right)
  | .setcc .ae (.reg .rax) => some .setAeAl
  | .movx false .d .b .rax (.reg .rax) => some .zeroExtendAl
  | i => (lowerOp i).map Op.toRegisterOp

private def proposeOps {α : Type} (lower : Instr → Option α) (offset : Nat) :
    Nat → List Byte → Except String (List α)
  | _, [] => .error "missing RET"
  | 0, _ => .error "decode fuel exhausted"
  | fuel + 1, bytes => do
    let some (i, n) := decode bytes | throw s!"undecodable or noncanonical encoding at +{offset}"
    let tail := bytes.drop n
    if i = .ret then
      if tail.isEmpty then return [] else throw "trailing bytes after RET"
    let some op := lower i | throw s!"unsupported instruction at +{offset}: {repr i}"
    return op :: (← proposeOps lower (offset + n) fuel tail)

private def propose (object : FunctionObject) : Except String Program := do
  let body := object.body
  let .set first :: rest ← proposeOps lowerOp 0 body.length body
    | throw "function needs an accumulator initialization before RET"
  return ⟨first, rest⟩

private def encodeInit : Init → Json
  | .constant value => .arr #[.str "constant", toJson value.toNat]
  | .addArg displacement => .arr #[.str "addArg", toJson displacement.toNat]
  | .zeroWithFlags => .arr #[.str "zeroWithFlags"]

private def encodeOp : Op → Json
  | .set value => .arr #[.str "set", encodeInit value]
  | .andMask mask => .arr #[.str "andMask", toJson mask.toNat]

private def encodeReg (r : Reg) : Json := toJson r.toBitVec.toNat

private def encodeRegisterOp : RegisterOp → Json
  | .move32 dst value => .arr #[.str "move32", encodeReg dst.reg, toJson value.toNat]
  | .zero32 dst => .arr #[.str "zero32", encodeReg dst.reg]
  | .leaArg disp => .arr #[.str "leaArg", toJson disp.toNat]
  | .andMask mask => .arr #[.str "andMask", toJson mask.toNat]
  | .cmpImm8 src imm => .arr #[.str "cmpImm8", encodeReg src, toJson imm.toNat]
  | .selectGe32 dst src => .arr #[.str "selectGe32", encodeReg dst.reg, encodeReg src]
  | .moveRax64 value => .arr #[.str "moveRax64", toJson value.toNat]
  | .cmpReg64 left right => .arr #[.str "cmpReg64", encodeReg left, encodeReg right]
  | .setAeAl => .arr #[.str "setAeAl"]
  | .zeroExtendAl => .arr #[.str "zeroExtendAl"]

public def main : List String → IO Unit
  | ["--registers", path] => do
    let input ← IO.FS.readFile path
    let object ← IO.ofExcept (readObject input)
    let body := object.body
    let ops ← IO.ofExcept (proposeOps lowerRegisters 0 body.length body)
    IO.println (Json.arr (ops.map encodeRegisterOp).toArray).compress
  | [path] => do
    let input ← IO.FS.readFile path
    let p ← IO.ofExcept (readObject input >>= propose)
    let json := Json.mkObj [("first", encodeInit p.first), ("rest", .arr (p.rest.map encodeOp).toArray)]
    IO.println json.compress
  | _ => throw (IO.userError "usage: sqlite-pure-propose [--registers] OBJECT.json")
