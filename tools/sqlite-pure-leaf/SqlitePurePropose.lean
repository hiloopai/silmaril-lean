module

import Lean.Data.Json
import Silmaril.X86.PureLeaf.Defs

open Lean (Json toJson)
open Silmaril.X86 (Byte)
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

private def lowerOp : Silmaril.X86.Ext.Instr → Option Op
  | .movI32 .rax value => some (.set (.constant value))
  | .lea .d .rax addr =>
    if addr.base = .reg .rdi ∧ addr.index = none then some (.set (.addArg addr.disp))
    else none
  | .aluI8 .d .and (.reg .rax) mask => some (.andMask mask)
  | .alu .d .xor (.reg .rax) .rax | .aluR .d .xor .rax (.reg .rax) =>
    some (.set .zeroWithFlags)
  | _ => none

private def proposeOps : List Silmaril.X86.Ext.Instr → Except String (List Op)
  | [.ret] => .ok []
  | .ret :: _ => .error "trailing instructions after RET"
  | [] => .error "missing RET"
  | i :: tail => do
    let some op := lowerOp i | throw s!"unsupported instruction {repr i}"
    return op :: (← proposeOps tail)

private def propose (object : FunctionObject) : Except String Program := do
  let body := object.body
  let some code := Silmaril.X86.Ext.decodeAll body.length body
    | throw "function body has an undecodable or noncanonical encoding"
  let .set first :: rest ← proposeOps code
    | throw "function needs an accumulator initialization before RET"
  return ⟨first, rest⟩

private def encodeInit : Init → Json
  | .constant value => .arr #[.str "constant", toJson value.toNat]
  | .addArg displacement => .arr #[.str "addArg", toJson displacement.toNat]
  | .zeroWithFlags => .arr #[.str "zeroWithFlags"]

private def encodeOp : Op → Json
  | .set value => .arr #[.str "set", encodeInit value]
  | .andMask mask => .arr #[.str "andMask", toJson mask.toNat]

public def main : List String → IO Unit
  | [path] => do
    let input ← IO.FS.readFile path
    let p ← IO.ofExcept (readObject input >>= propose)
    let json := Json.mkObj [("first", encodeInit p.first), ("rest", .arr (p.rest.map encodeOp).toArray)]
    IO.println json.compress
  | _ => throw (IO.userError "usage: sqlite-pure-propose OBJECT.json")
