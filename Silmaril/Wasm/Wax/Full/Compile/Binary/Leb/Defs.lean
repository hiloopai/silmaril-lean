module

@[expose] public section

/-! # LEB128 writers for the Wax binary encoder

The `uint`, `sint`, `sint32`, `sint64` and `uint64` writers of `Encoder` in
`src/lib-wasm/wasm_output.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/wasm_output.ml),
as total functions on `Nat` and `Int`: shortest LEB128, low seven-bit group first
([WebAssembly Core 3.0 §5.2.2](https://webassembly.github.io/spec/core/binary/values.html#integers)).
Upstream's `asr 7` is floor division, which is Lean's `Int` division by a positive
divisor; `land 127` is `Int.emod 128`.

The width checks (`u32`, `u64`, `s33`, `s32`, `s64`) are where the encoder refuses a
value that its binary field cannot hold, instead of writing an unreadable binary.
`ulebValue` and `slebValue` read a byte list back; `Thms` proves both round trips.
-/

namespace Silmaril.Wasm.Wax.Full.Binary

/-- Unsigned LEB128 (`uint`, `uint64`). -/
def uleb (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (128 + n % 128).toUInt8 :: uleb (n / 128)
termination_by n
decreasing_by omega

/-- Signed LEB128 (`sint`, `sint32`, `sint64`). -/
def sleb (i : Int) : List UInt8 :=
  if -64 ≤ i ∧ i < 64 then [(i % 128).toNat.toUInt8]
  else (128 + (i % 128).toNat).toUInt8 :: sleb (i / 128)
termination_by i.natAbs
decreasing_by omega

/-- The value of an unsigned LEB128 byte list (continuation bits ignored). -/
def ulebValue : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat % 128 + 128 * ulebValue bs

/-- The value of a signed LEB128 byte list: groups as in `ulebValue`, sign-extended
from bit 6 of the last byte. -/
def slebValue : List UInt8 → Int
  | [] => 0
  | [b] => if b.toNat % 128 < 64 then (b.toNat % 128 : Int) else (b.toNat % 128 : Int) - 128
  | b :: bs => (b.toNat % 128 : Int) + 128 * slebValue bs

/-- A `u32` field. -/
def u32? (n : Nat) (what : String) : Except String (List UInt8) :=
  if n < 2 ^ 32 then .ok (uleb n) else .error s!"{what} {n} does not fit in u32"

/-- A `u64` field. -/
def u64? (n : Nat) (what : String) : Except String (List UInt8) :=
  if n < 2 ^ 64 then .ok (uleb n) else .error s!"{what} {n} does not fit in u64"

/-- A signed field of `bits` bits (`s33` for a block type index). -/
def sN? (bits : Nat) (i : Int) (what : String) : Except String (List UInt8) :=
  if -(2 ^ (bits - 1) : Int) ≤ i ∧ i < 2 ^ (bits - 1) then .ok (sleb i)
  else .error s!"{what} {i} does not fit in s{bits}"

end Silmaril.Wasm.Wax.Full.Binary
