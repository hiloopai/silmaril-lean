module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthDefs
public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Wasm.Binary.Core.Modules
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwEncode

@[expose] public section

/-! # The production encoder succeeds on the parameter-write subprofile

For every integer type `t`, write list `ws` and value `e`, the production encoder
`Binaryen.Exe.encodeModule?` succeeds on `pwMod t ws e` (`XTreeSource.Defs`), provided
`pwBound ws e + 8 < 2 ^ 32` (`pwMod_encodeModule_ok`).

`pwMod t ws e` is `treeMod t (pwCode t ws e)` by definition (`pwMod_eq_treeMod`): one type
`(t, t) → t`, one function with no locals and body `pwCode t ws e`, one export `"run"`.

**The bound.** `pwBound ws e` bounds the encoded instruction bytes of `pwCode t ws e`: each write
`(k, a)` costs `instrBound a` for its tree plus two bytes for `local.set k` (`0x21`, then `k < 2`
as one LEB128 byte), and the value costs `instrBound e` (`encInstrs_pwCode_bound`). With the
`end` byte the expression has at most `pwBound ws e + 1` bytes (`encExpr_pwCode_bound`).

The encoder's `u32` guards on these bytes are exactly two, each stated as its own theorem:
1. `encCode_pw_eq`: `encCode` writes `encU32 (locals ++ expr).length`; the empty locals vector is
   one byte, so this needs `pwBound ws e + 2 < 2 ^ 32`;
2. `encCodeSection_pw_eq`: `encSection 10` writes `encU32` of the code-vector length; that payload
   is the count byte, at most five bytes of entry size, the locals byte and the expression, so at
   most `pwBound ws e + 8` bytes, hence the constant `8`.

Every other count and section (one type, one function, one export, the empty sections) is
closed and fixed, so needs no hypothesis. The data-count branch is admitted because the body
mentions no data index (`pwMod_encode_admitted`).

**Scope.** Success of the encoder only; no claim about the bytes' decoding or semantics. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe

/-- The function body of `pwMod t ws e`: each write's tree and `local.set`, then the value. -/
def pwCode (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : List Silmaril.Wasm.Instr :=
  (ws.map fun w => (w.1.val, w.2.toX t)).flatMap xsetCode ++ (e.toX t).code

/-- Upper bound on the encoded instruction bytes of `pwCode t ws e`. -/
def pwBound (ws : List (Fin 2 × OpTree)) (e : OpTree) : Nat :=
  (ws.map fun w => instrBound w.2 + 2).sum + instrBound e

theorem pwMod_eq_treeMod (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    pwMod t ws e = treeMod t (pwCode t ws e) := rfl

theorem pwBound_nil (e : OpTree) : pwBound [] e = instrBound e := by
  simp [pwBound]

theorem OpTree.toX_code (t : IntType) (a : OpTree) : (a.toX t).code = a.code t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.toX_code t a

/-- `local.set k` for a parameter `k < 2` encodes as two bytes. -/
theorem encInstrs_localSet_fin2 (k : Fin 2) :
    encInstrs [Silmaril.Wasm.Instr.localSet ⟨Wax.Full.Decompile.Convert.idx k.val⟩] =
      .ok [0x21, UInt8.ofNat k.val] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.encInstrs_localSet k

theorem encInstrs_pwCode_bound (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ bs, encInstrs (pwCode t ws e) = .ok bs ∧ bs.length ≤ pwBound ws e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.encInstrs_code_bound t ws e

/-- **Bound lemma.** The encoded expression has at most `pwBound ws e + 1` bytes. -/
theorem encExpr_pwCode_bound (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ∃ bs, encExpr (pwCode t ws e) = .ok bs ∧ bs.length ≤ pwBound ws e + 1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.encExpr_code_bound t ws e

/-- The encoder's data-count admission holds: the body mentions no data index. -/
theorem pwMod_encode_admitted (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    ((true && !(pwMod t ws e).data.isEmpty) ||
      (codesDataIdxs ((pwMod t ws e).funcs.map fun f => (f.locals, f.body))).isEmpty) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.pwMod_encode_admitted t ws e

/-- **Bound use 1:** the `encU32 (locals ++ expr).length` frame inside `encCode`. -/
theorem encCode_pw_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : pwBound ws e + 2 < 2 ^ 32) :
    ∃ body, encExpr (pwCode t ws e) = .ok body ∧
      encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] (pwCode t ws e)) =
        .ok (encU ([0] ++ body).length ++ ([0] ++ body)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.encCode_eq t ws e hbound

/-- The code vector: the singleton entry with the one-element count prefix. -/
theorem encCodeVec_pw_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : pwBound ws e + 2 < 2 ^ 32) :
    ∃ body, encExpr (pwCode t ws e) = .ok body ∧
      encVec encCode (pwMod t ws e).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.encCodeVec_eq t ws e hbound

/-- **Bound use 2:** the `encSection 10` frame on the code vector. -/
theorem encCodeSection_pw_eq (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : pwBound ws e + 8 < 2 ^ 32) :
    ∃ body, encExpr (pwCode t ws e) = .ok body ∧
      encVec encCode (pwMod t ws e).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.encCodeSection_eq t ws e hbound

/-- **The production encoder succeeds on the parameter-write subprofile.** -/
theorem pwMod_encodeModule_ok (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hbound : pwBound ws e + 8 < 2 ^ 32) : ∃ bs, encodeModule? (pwMod t ws e) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwEncode.encodeModule_ok t ws e hbound

/-- The empty-writes case, by specialization (`pwBound [] e = instrBound e`). -/
theorem pwMod_encodeModule_ok_nil (t : IntType) (e : OpTree) (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ bs, encodeModule? (pwMod t [] e) = .ok bs :=
  pwMod_encodeModule_ok t [] e (by rw [pwBound_nil]; exact hsize)

end Silmaril.Wasm.Wax.Full.Decompile.Param
