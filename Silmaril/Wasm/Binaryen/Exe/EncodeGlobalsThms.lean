module

public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeGlobals

@[expose] public section

/-! # The production encoder on defined numeric globals

Exact bytes and length bounds of `encInstr`, `encExpr`, `encGlobal` and the global section of
`encodeModuleWith?` on numeric globals with constant initializers. Every constant is read off the
production encoder (`Encode.lean`, `FloatEncode.lean`):

* `global.get x` is `0x23` then `encU x`, `global.set x` is `0x24` then `encU x` (`encInstr`);
* a global type is its value type byte (`encIntType`: `i32` `0x7F`, `i64` `0x7E`;
  `encFloatType`: `f32` `0x7D`, `f64` `0x7C`) then its mutability byte (`encMut`: `const`
  `0x00`, `var` `0x01`), written inline by `encGlobal` (there is no separate `encGlobalType`);
* `i32.const`/`i64.const` are `0x41`/`0x42` then signed LEB128 of `b.toInt` (`intTypeBase`);
  `f32.const`/`f64.const` are `0x43`/`0x44` then 4/8 little-endian bytes (`floatTypeBase`,
  `encFloatBits`); an expression ends with `0x0B` (`encExpr`);
* the global section has id `6` and count `m.globals.length` (`encodeModuleWith?`).

The statements are about the encoder only. On the decoder side, `encGlobal_sound` puts the bytes
of `encGlobal_int`/`encGlobal_float` in `Binary.Core.Global Forms.all`, and
`Binary.Core.Decode.readGlobal_complete` reads them back; both compose in one line (see
`EncodeGlobalsTests`). -/

namespace Silmaril.Wasm.Binaryen.Exe

open Silmaril.Wasm

/-! ## Global indices -/

theorem encInstrs_globalGet (k : Fin (2 ^ 32)) :
    encInstrs [.globalGet ⟨k⟩] = .ok ([0x23] ++ encU k.val) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encInstrs_globalGet k

theorem encInstrs_globalSet (k : Fin (2 ^ 32)) :
    encInstrs [.globalSet ⟨k⟩] = .ok ([0x24] ++ encU k.val) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encInstrs_globalSet k

/-- An opcode byte and a global index take at most six bytes. -/
theorem globalIdx_length_le (op : UInt8) (k : Fin (2 ^ 32)) :
    ([op] ++ encU k.val).length ≤ 6 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.globalIdx_length_le op k

/-! ## Constant initializers -/

theorem encExpr_i32Const (b : BitVec 32) :
    encExpr [.intConst .i32 b] = .ok ([0x41] ++ encS b.toInt ++ [0x0B]) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encExpr_i32Const b

theorem encExpr_i64Const (b : BitVec 64) :
    encExpr [.intConst .i64 b] = .ok ([0x42] ++ encS b.toInt ++ [0x0B]) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encExpr_i64Const b

theorem encExpr_f32Const (b : BitVec 32) :
    encExpr [.floatConst .f32 b] = .ok ([0x43] ++ encLE 4 b.toNat ++ [0x0B]) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encExpr_f32Const b

theorem encExpr_f64Const (b : BitVec 64) :
    encExpr [.floatConst .f64 b] = .ok ([0x44] ++ encLE 8 b.toNat ++ [0x0B]) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encExpr_f64Const b

theorem encExpr_globalGet (k : Fin (2 ^ 32)) :
    encExpr [.globalGet ⟨k⟩] = .ok ([0x23] ++ encU k.val ++ [0x0B]) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encExpr_globalGet k

theorem i32Const_length_le (b : BitVec 32) : ([0x41] ++ encS b.toInt ++ [0x0B]).length ≤ 7 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.i32Const_length_le b

theorem i64Const_length_le (b : BitVec 64) : ([0x42] ++ encS b.toInt ++ [0x0B]).length ≤ 12 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.i64Const_length_le b

theorem f32Const_length (b : BitVec 32) : ([0x43] ++ encLE 4 b.toNat ++ [0x0B]).length = 6 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.f32Const_length b

theorem f64Const_length (b : BitVec 64) : ([0x44] ++ encLE 8 b.toNat ++ [0x0B]).length = 10 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.f64Const_length b

theorem globalGetExpr_length_le (k : Fin (2 ^ 32)) :
    ([0x23] ++ encU k.val ++ [0x0B]).length ≤ 7 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.globalGetExpr_length_le k

/-- Every constant initializer (an integer or float constant, or `global.get`) encodes within
12 bytes. -/
theorem encExpr_const_ok_le (e : Expr)
    (h : (∃ t b, e = [.intConst t b]) ∨ (∃ t b, e = [.floatConst t b]) ∨
      (∃ x, e = [.globalGet x])) :
    ∃ bs, encExpr e = .ok bs ∧ bs.length ≤ 12 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encExpr_const_ok_le e h

/-! ## One global -/

/-- An integer-typed global: value type byte, mutability byte, then its initializer. -/
theorem encGlobal_int (mu : Mutability) (t : IntType) (e : Expr) (be : List UInt8)
    (h : encExpr e = .ok be) :
    encGlobal ⟨⟨mu, .num (.int t)⟩, e⟩ = .ok ([encIntType t, encMut mu] ++ be) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encGlobal_int mu t e be h

/-- A float-typed global: value type byte, mutability byte, then its initializer. -/
theorem encGlobal_float (mu : Mutability) (t : FloatType) (e : Expr) (be : List UInt8)
    (h : encExpr e = .ok be) :
    encGlobal ⟨⟨mu, .num (.float t)⟩, e⟩ = .ok ([encFloatType t, encMut mu] ++ be) :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encGlobal_float mu t e be h

/-- A numeric global with a constant initializer encodes within 14 bytes. -/
theorem encGlobal_const_ok_le (g : Global) (hv : ∃ v : NumType, g.type.value = .num v)
    (hi : (∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
      (∃ x, g.init = [.globalGet x])) :
    ∃ bs, encGlobal g = .ok bs ∧ bs.length ≤ 14 :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encGlobal_const_ok_le g hv hi

/-! ## The global section -/

/-- The global vector: the `u32` count, then at most 14 bytes per global. -/
theorem encVec_globals_ok_le (gs : List Global) (hlen : gs.length < 2 ^ 32)
    (hc : ∀ g ∈ gs, (∃ v : NumType, g.type.value = .num v) ∧
      ((∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
        (∃ x, g.init = [.globalGet x]))) :
    ∃ body, encVec encGlobal gs = .ok (encU gs.length ++ body) ∧
      body.length ≤ 14 * gs.length ∧ (encU gs.length ++ body).length ≤ 5 + 14 * gs.length :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encVec_globals_ok_le gs hlen hc

/-- **The global section** as `encodeModuleWith?` writes it (`encSection 6 m.globals.length`):
id `6`, the `u32` size of the vector, then the vector. The frame guard bounds the vector below
`2 ^ 32` bytes. -/
theorem encGlobalSection_ok (gs : List Global) (hne : gs ≠ [])
    (hframe : 5 + 14 * gs.length < 2 ^ 32)
    (hc : ∀ g ∈ gs, (∃ v : NumType, g.type.value = .num v) ∧
      ((∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
        (∃ x, g.init = [.globalGet x]))) :
    ∃ vec, encVec encGlobal gs = .ok vec ∧ vec.length ≤ 5 + 14 * gs.length ∧
      encSection 6 gs.length vec = .ok ([6] ++ encU vec.length ++ vec) ∧
      ([6] ++ encU vec.length ++ vec).length ≤ 11 + 14 * gs.length :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encGlobalSection_ok gs hne hframe hc

/-- Without globals the section is omitted. -/
theorem encGlobalSection_nil :
    encVec encGlobal ([] : List Global) = .ok [0] ∧ encSection 6 0 [0] = .ok [] :=
  Proofs.Wasm.Binaryen.Exe.EncodeGlobals.encGlobalSection_nil

end Silmaril.Wasm.Binaryen.Exe
