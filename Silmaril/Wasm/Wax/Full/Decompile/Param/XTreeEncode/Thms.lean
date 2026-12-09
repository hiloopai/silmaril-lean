module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreeEncode

@[expose] public section

/-! # The production encoder on `XTree` code, with byte bounds

`xBound`, `XTree.encOk` and the per-kind constants are in `XTreeEncode.Defs`.

* **LEB128.** An index `Convert.idx k` is `k % 2 ^ 32`, so its `encU` has at most 5 bytes for
  every `k` (`idx_encU_le_five`): the index guard is total. A 32-bit (64-bit) constant's `encS`
  has at most 5 (10) bytes (`encS_toInt_i32_length_le`, `encS_toInt_i64_length_le`).
* **Opcodes.** Conversions take `cvtLen c` bytes (`encConvert_length`): the saturating
  truncations are the only two-byte opcodes here. `intUnOpcode` succeeds exactly on valid
  operators (`intUnOpcode_ok`, `intUnOpcode_error`), so the guard `XTree.encOk` is necessary.
* **Trees.** `encInstrs_xtree_bound`/`encInstrs_xtrees_bound`: under the guard, `a.code` encodes
  to at most `xBound a` bytes, by mutual induction over `XTree` and `List XTree`. With `end` the
  expression has at most `xBound a + 1` (`encExpr_xtree_bound`).
* **Writes.** `local.set` adds at most 6 bytes (`encInstrs_xset_bound`), and a function's code
  `f.sets.flatMap xsetCode ++ f.body.code` encodes within `xsetsBound f.sets + xBound f.body`
  (`encInstrs_xsets_body_bound`, `encInstrs_xfn_bound`).
* **The guard from typing.** A well-typed tree meets the guard (`XTree.encOk_of_ty?`), so every
  function of a module passing `xtypesOkL` encodes (`encInstrs_xfn_bound_of_xtypesOkL`).

The bounds are about encoding only: no decompile hypothesis and no `u32` code-size guard. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

/-! ## LEB128 and opcodes -/

/-- The index guard is total: `Convert.idx k < 2 ^ 32`, so its LEB128 has at most 5 bytes. -/
theorem idx_encU_le_five (k : Nat) : (encU (Convert.idx k).val).length ≤ 5 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.idx_encU_le_five k

/-- Signed LEB128 of a value in `[-64 * 128 ^ k, 64 * 128 ^ k)` has at most `k + 1` bytes. -/
theorem encS_length_le (k : Nat) (i : Int) (h1 : -(64 * 128 ^ k : Int) ≤ i)
    (h2 : i < 64 * 128 ^ k) : (encS i).length ≤ k + 1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encS_length_le k i h1 h2

/-- An integer constant's opcode and signed LEB128 take at most `sConstBound t` bytes. -/
theorem encS_toInt_length_le (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    (encS b.toInt).length + 1 ≤ sConstBound t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encS_toInt_length_le t b

theorem encS_toInt_i32_length_le (b : BitVec 32) : (encS b.toInt).length ≤ 5 :=
  Nat.le_of_succ_le_succ (encS_toInt_length_le .i32 b)

theorem encS_toInt_i64_length_le (b : BitVec 64) : (encS b.toInt).length ≤ 10 :=
  Nat.le_of_succ_le_succ (encS_toInt_length_le .i64 b)

/-- Conversions: two bytes for the saturating truncations (`0xFC n`), one otherwise. -/
theorem encConvert_length (c : Silmaril.Wasm.ConvertOp) : (encConvert c).length = cvtLen c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encConvert_length c

/-- A numeric block type is one byte. -/
theorem encBlockType_num (t : Silmaril.Wasm.NumType) : ∃ x, encBlockType (.value (.num t)) = .ok [x] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encBlockType_num t

/-- A valid integer unary operator has a one-byte opcode. -/
theorem intUnOpcode_ok (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntUnOp) (h : o.valid t = true) :
    ∃ b, intUnOpcode t o = .ok b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.intUnOpcode_ok t o h

/-- An invalid one is rejected, so the guard `XTree.encOk` is necessary. -/
theorem intUnOpcode_error (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntUnOp) (h : o.valid t = false) :
    ∃ e, intUnOpcode t o = .error e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.intUnOpcode_error t o h

/-! ## Trees -/

/-- **The code of a tree encodes**, within `xBound a` bytes. -/
theorem encInstrs_xtree_bound (a : XTree) (h : a.encOk = true) :
    ∃ bs, encInstrs a.code = .ok bs ∧ bs.length ≤ xBound a :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encInstrs_xtree_bound a h

/-- The code of a list of trees (call operands) encodes, within `xBounds as` bytes. -/
theorem encInstrs_xtrees_bound (as : List XTree) (h : XTree.encOks as = true) :
    ∃ bs, encInstrs (XTree.codes as) = .ok bs ∧ bs.length ≤ xBounds as :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encInstrs_xtrees_bound as h

/-- With `end`, the expression of a tree has at most `xBound a + 1` bytes. -/
theorem encExpr_xtree_bound (a : XTree) (h : a.encOk = true) :
    ∃ bs, encExpr a.code = .ok bs ∧ bs.length ≤ xBound a + 1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encExpr_xtree_bound a h

/-! ## Write statements and function code -/

/-- A write statement: its tree, then `local.set` (at most 6 bytes). -/
theorem encInstrs_xset_bound (w : Nat × XTree) (h : w.2.encOk = true) :
    ∃ bs, encInstrs (xsetCode w) = .ok bs ∧ bs.length ≤ xBound w.2 + 6 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encInstrs_xset_bound w h

/-- Write statements followed by a value tree, the `XFnL.toB` code shape. -/
theorem encInstrs_xsets_body_bound (ws : List (Nat × XTree)) (body : XTree)
    (hws : xsetsEncOk ws = true) (hb : body.encOk = true) :
    ∃ bs, encInstrs (ws.flatMap xsetCode ++ body.code) = .ok bs ∧
      bs.length ≤ xsetsBound ws + xBound body :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encInstrs_xsets_body_bound ws body hws hb

/-- A function's code (`XFnL.toB`). -/
theorem encInstrs_xfn_bound (f : XFnL) (hws : xsetsEncOk f.sets = true)
    (hb : f.body.encOk = true) :
    ∃ bs, encInstrs f.toB.code = .ok bs ∧ bs.length ≤ xsetsBound f.sets + xBound f.body :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encInstrs_xfn_bound f hws hb

/-! ## The guard from typing -/

/-- A well-typed tree meets the encoder guard. -/
theorem XTree.encOk_of_ty? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) (a : XTree) (t : Silmaril.Wasm.NumType)
    (h : a.ty? ps sigs = some t) : a.encOk = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encOk_of_ty? ps sigs a t h

/-- Well-typed operands meet the encoder guard. -/
theorem XTree.encOks_of_tys? (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig) (as : List XTree)
    (ts : List Silmaril.Wasm.NumType) (h : XTree.tys? ps sigs as = some ts) : XTree.encOks as = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encOks_of_tys? ps sigs as ts h

/-- A well-typed write statement meets the encoder guard. -/
theorem encOk_of_xsetOk (ps ls : List Silmaril.Wasm.NumType) (sigs : List NumSig) (w : Nat × XTree)
    (h : xsetOk ps ls sigs w = true) : w.2.encOk = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encOk_of_xsetOk ps ls sigs w h

/-- Every function of a module passing `xtypesOkL` has encodable code within its bound. -/
theorem encInstrs_xfn_bound_of_xtypesOkL (fs : List (String × XFnL)) (h : xtypesOkL fs = true)
    (p : String × XFnL) (hp : p ∈ fs) :
    ∃ bs, encInstrs p.2.toB.code = .ok bs ∧
      bs.length ≤ xsetsBound p.2.sets + xBound p.2.body :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode.encInstrs_xfn_bound_of_xtypesOkL fs h p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param
