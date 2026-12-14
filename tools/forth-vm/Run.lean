module

import Silmaril.Wasm.Execution.ForthSource.Defs
import Silmaril.Wasm.Execution.ForthVM.Bytes
meta import Silmaril.Wasm.Execution.ForthSource.Defs
meta import Silmaril.Wasm.Execution.ForthVM.Bytes

/-! Run concrete Forth on the fixed Wasm module and compare with signed Forth. -/

open Silmaril.Wasm.Execution
open Silmaril.Calculi.Forth.Variants

-- Only the fixed module bytes and two unsigned 32-bit integers go to Node.
private def js : String := "
  const [hex, code, input] = process.argv.slice(1)
  const moduleBytes = Buffer.from(hex, 'hex')
  const vm = new WebAssembly.Instance(new WebAssembly.Module(moduleBytes))
  console.log(vm.exports.eval(Number(code), Number(input)).toString())"

private def reject (message : String) : IO UInt32 := do
  IO.eprintln message
  return 1

public def main (args : List String) : IO UInt32 := do
  let [text, arg] := args
    | reject "usage: lake env lean --run tools/forth-vm/Run.lean 'FORTH TEXT' INTEGER"
  let some input := arg.toInt? | reject "expected an integer input"
  match ForthSource.compile text with
  | .error e => reject (reprStr e)
  | .ok p =>
    let .ok [n] := Signed.interpret 32 text p.fuel [input]
      | reject "unexpected signed Forth result"
    let bytes := String.join (ForthVM.bytes.data.toList.map (fun b => b.toBitVec.toHex))
    let raw ← IO.Process.run { cmd := "node", args := #["-e", js, "--", bytes,
      toString p.code.toNat, toString (BitVec.ofInt 32 input).toNat] }
    let result := raw.trimAscii.toString
    unless result == toString (BitVec.ofInt 32 n).toNat do
      return ← reject "Wasm and signed Forth disagree"
    IO.println s!"code=0x{p.code.toHex}  fuel={p.fuel}  i64={result}  signed={n}"
    return 0
