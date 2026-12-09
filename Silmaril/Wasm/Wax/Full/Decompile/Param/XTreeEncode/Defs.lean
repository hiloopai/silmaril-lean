module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs

@[expose] public section

/-! # Byte bounds for the production encoder on `XTree` code

`XTree.code` (`XTrees.Defs`) is encoded by production `encInstrs`
(`Silmaril/Wasm/Binaryen/Exe/Encode.lean`). This file gives the structural byte bound `xBound`
and the one encoder guard, `XTree.encOk`.

**The guard.** Every instruction of `XTree.code` is encoded unconditionally except an integer
unary operator: `intUnOpcode` throws for a sign extension that is not narrower than its type
(`i32.extend32_s`, `i32.extend64_s`, `i64.extend64_s`). So `XTree.encOk` asks `o.valid t` at every
`iun t o _` node, inside block and `if` bodies and call operands too. It is a purely syntactic
encoder condition; a well-typed tree satisfies it (`XTree.encOk_of_ty?`).

**Per-kind constants** (every one read off `encInstr`):
* `local.get`, `local.tee`, `local.set`, `call`: one opcode byte (`0x20`, `0x22`, `0x21`, `0x10`)
  and `encIdx`, the unsigned LEB128 of an index below `2 ^ 32` (at most 5 bytes): **6**;
* `i32.const`/`i64.const`: opcode (`0x41`/`0x42`) and `encS b.toInt`, at most 5/10 bytes:
  **6**/**11** (`sConstBound`);
* `f32.const`/`f64.const`: opcode (`0x43`/`0x44`) and `encFloatBits`, exactly 4/8 bytes:
  **5**/**9** (`fConstBound`);
* integer and float binary, relational and unary operators, `eqz`, and integer unary operators:
  one opcode byte (`intTypeBase`, `floatTypeBase`, `intUnOpcode`; the sign extensions are the
  one-byte `0xC0`–`0xC4`): **1**;
* conversions: `encConvert`, one byte except the saturating truncations `0xFC n`: `cvtLen`;
* `select` (no type annotation): `0x1B`: **1**;
* `block t body`: `0x02`, the one-byte block type of a numeric value type (`encBlockType` via
  `encValType`), the body, `0x0B`: body **+ 3**;
* `if t a b` after its condition: `0x04`, the block type, `a`, then `0x05` and `b` unless `b` is
  empty (which the encoder omits), then `0x0B`: branches **+ 4**, an upper bound in both cases. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Bytes of an integer constant instruction: the opcode and the signed LEB128 of a 32-bit
(at most 5 bytes) or 64-bit (at most 10 bytes) value. -/
def sConstBound : Silmaril.Wasm.IntType → Nat
  | .i32 => 6
  | .i64 => 11

/-- Bytes of a float constant instruction: the opcode and the 4 or 8 little-endian bytes. -/
def fConstBound : Silmaril.Wasm.FloatType → Nat
  | .f32 => 5
  | .f64 => 9

/-- Bytes of a conversion (`encConvert`): two for the `0xFC`-prefixed saturating truncations,
one otherwise. -/
def cvtLen : Silmaril.Wasm.ConvertOp → Nat
  | .truncSat _ _ _ => 2
  | _ => 1

mutual
/-- The encoder guard: every integer unary operator, anywhere in the tree, is valid at its
type. -/
def XTree.encOk : XTree → Bool
  | .local _ | .int _ _ | .flt _ _ => true
  | .tee _ a | .eqz _ a | .funop _ _ a | .cvt _ a => a.encOk
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => a.encOk && b.encOk
  | .sel a b c => a.encOk && b.encOk && c.encOk
  | .block _ e => e.encOk
  | .ite _ c a b => c.encOk && a.encOk && b.encOk
  | .call _ args => XTree.encOks args
  | .iun t o a => o.valid t && a.encOk

/-- The encoder guard on a list of trees. -/
def XTree.encOks : List XTree → Bool
  | [] => true
  | a :: as => a.encOk && XTree.encOks as
end

mutual
/-- Upper bound on the encoded instruction bytes of `a.code`. -/
def xBound : XTree → Nat
  | .local _ => 6
  | .int t _ => sConstBound t
  | .flt t _ => fConstBound t
  | .tee _ a => xBound a + 6
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => xBound a + xBound b + 1
  | .eqz _ a | .funop _ _ a | .iun _ _ a => xBound a + 1
  | .sel a b c => xBound a + xBound b + xBound c + 1
  | .block _ e => xBound e + 3
  | .ite _ c a b => xBound c + xBound a + xBound b + 4
  | .call _ args => xBounds args + 6
  | .cvt c a => xBound a + cvtLen c

/-- Upper bound on the encoded instruction bytes of `XTree.codes as`. -/
def xBounds : List XTree → Nat
  | [] => 0
  | a :: as => xBound a + xBounds as
end

/-- Upper bound on the encoded bytes of a list of write statements: each tree and its
`local.set`. -/
def xsetsBound (ws : List (Nat × XTree)) : Nat :=
  (ws.map fun w => xBound w.2 + 6).sum

/-- The encoder guard on every write statement's tree. -/
def xsetsEncOk (ws : List (Nat × XTree)) : Bool :=
  ws.all fun w => w.2.encOk

end Silmaril.Wasm.Wax.Full.Decompile.Param
