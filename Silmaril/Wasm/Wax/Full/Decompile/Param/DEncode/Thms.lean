module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Binary.Core.Modules
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDEncode

@[expose] public section

/-! # The declared-locals profile from its encoder bytes

The byte direction for `dMod f` (`DFn.Defs`): one exported function `run : (t, t) → t` with
`nl` declared locals of type `t`, writes to any local, and a result read of any local.

**Generic facts** (independent of `DFn`):
* `encLocals_replicate`: a run of `n < 2 ^ 32` equal numeric locals is written as `[0]` when
  `n = 0` (`encLocals_replicate_zero`), and otherwise as one group `encU 1 ++ encU n ++ [byte]`
  (`groupLocals_replicate_succ`), at most seven bytes (`encLocals_replicate_length`);
* `encInstrs_localSet_wide`, `encInstrs_localGet_wide`: `local.set`/`local.get` of any index
  `k < 2 ^ 32` is `1 + |encU k|` bytes, at most six (`encU_length_le_five`).

**Decoder limit** (`dMod_withinLocalsLimit`): `f.nl ≤ Decode.maxLocals`. It is used only by
the byte bridge (`decompileBytes_of_encoded_decompile`), not by the encoder.

**Code framing bound.** `dBound f` (`DEncode.Defs`) bounds the instruction bytes of the body
(`encInstrs_dCode_bound`); with `end` the expression has at most `dBound f + 1` bytes
(`encExpr_dCode_bound`). The encoder's `u32` guards on these bytes are two:
1. `encCode_d_eq`/`encCode_d_ok`: `encCode` writes `encU32 (locals ++ expr).length`, and
   `locals ++ expr` has at most `7 + (dBound f + 1) = dBound f + 8` bytes, so this guard needs
   `dBound f + 8 < 2 ^ 32`;
2. `encCodeSection_d_ok`: `encSection 10` writes `encU32` of the code-vector length, which adds
   one count byte and at most five bytes of entry size, so at most `dBound f + 14` bytes; this
   guard needs `dBound f + 14 < 2 ^ 32`, the hypothesis of `dMod_encodeModule_ok`.

The type, function and export sections are those of `treeMod` and need no hypothesis; the
data-count branch is admitted because the body mentions no data index.

**Composition** (`dMod_encode_decompileBytes`): under both hypotheses the encoder writes bytes
that production `decompileBytes` reads back to the expected AST.

**Scope.** Forward results only: encoder success and byte decompile under the stated
hypotheses. Nothing is claimed about what happens when either hypothesis fails, nor about
recompilation, lowering or semantics. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe

/-! ## Generic facts -/

/-- `encU` of a `u32` has at most five bytes. -/
theorem encU_length_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encU_length_le_five h

theorem encValType_num (v : Silmaril.Wasm.NumType) :
    encValType (.num v) = .ok [numTypeByte v] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encValType_num v

/-- A nonempty run of equal locals is one group. -/
theorem groupLocals_replicate_succ (n : Nat) (x : Silmaril.Wasm.ValType) :
    groupLocals (List.replicate (n + 1) x) = [(n + 1, x)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.groupLocals_replicate_succ n x

/-- No locals: the empty vector, one byte. -/
theorem encLocals_replicate_zero (x : Silmaril.Wasm.ValType) :
    encLocals (List.replicate 0 x) = .ok [0] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encLocals_replicate_zero x

theorem encLocals_replicate_succ (n : Nat) (x : Silmaril.Wasm.ValType) {vb : List UInt8}
    (hn : n + 1 < 2 ^ 32) (hv : encValType x = .ok vb) :
    encLocals (List.replicate (n + 1) x) = .ok (encU 1 ++ encU (n + 1) ++ vb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encLocals_replicate_succ n x hn hv

/-- **A run of `n` equal numeric locals.** -/
theorem encLocals_replicate (n : Nat) (v : Silmaril.Wasm.NumType) (hn : n < 2 ^ 32) :
    encLocals (List.replicate n (.num v)) =
      .ok (if n = 0 then [0] else encU 1 ++ encU n ++ [numTypeByte v]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encLocals_replicate n v hn

theorem encLocals_replicate_length (n : Nat) (v : Silmaril.Wasm.NumType) (hn : n < 2 ^ 32) :
    ∃ lb, encLocals (List.replicate n (.num v)) = .ok lb ∧ lb.length ≤ 7 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encLocals_replicate_length n v hn

/-- `local.set k` for any index. -/
theorem encInstrs_localSet_wide (k : Fin (2 ^ 32)) :
    encInstrs [Silmaril.Wasm.Instr.localSet ⟨k⟩] = .ok ([0x21] ++ encU k.val) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encInstrs_localSet_wide k

/-- `local.get k` for any index. -/
theorem encInstrs_localGet_wide (k : Fin (2 ^ 32)) :
    encInstrs [Silmaril.Wasm.Instr.localGet ⟨k⟩] = .ok ([0x20] ++ encU k.val) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encInstrs_localGet_wide k

/-- A one-byte opcode and an index: at most six bytes. -/
theorem length_opcode_idx_le_six (b : UInt8) (k : Fin (2 ^ 32)) :
    ([b] ++ encU k.val).length ≤ 6 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.length_wide b k

/-! ## The body -/

theorem dMod_funcs (f : DFn) : (dMod f).funcs = [dFunc f] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.dMod_funcs f

theorem encInstrs_dCode_bound (f : DFn) :
    ∃ bs, encInstrs (dCode f) = .ok bs ∧ bs.length ≤ dBound f :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encInstrs_dCode_bound f

theorem encExpr_dCode_bound (f : DFn) :
    ∃ bs, encExpr (dCode f) = .ok bs ∧ bs.length ≤ dBound f + 1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encExpr_dCode_bound f

/-- The encoder's data-count admission holds: the body mentions no data index. -/
theorem dMod_encode_admitted (f : DFn) :
    ((true && !(dMod f).data.isEmpty) ||
      (codesDataIdxs ((dMod f).funcs.map fun f => (f.locals, f.body))).isEmpty) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.dMod_encode_admitted f

/-! ## Decoder limit -/

/-- **Decoder limit.** Used only by the byte bridge, not by the encoder. -/
theorem dMod_withinLocalsLimit (f : DFn) (hnl : f.nl ≤ Decode.maxLocals) :
    WithinLocalsLimit (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.dMod_withinLocalsLimit f hnl

/-! ## Code framing -/

/-- **Bound use 1:** the `encU32 (locals ++ expr).length` frame inside `encCode`, which needs
`dBound f + 8 < 2 ^ 32`. -/
theorem encCode_d_eq (f : DFn) (hbound : dBound f + 8 < 2 ^ 32) :
    ∃ l body, encLocals (List.replicate f.nl (.num (.int f.t))) = .ok l ∧
      encExpr (dCode f) = .ok body ∧ (l ++ body).length ≤ dBound f + 8 ∧
      encCode (dFunc f) = .ok (encU (l ++ body).length ++ (l ++ body)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encCode_d_eq f hbound

theorem encCode_d_ok (f : DFn) (hbound : dBound f + 8 < 2 ^ 32) :
    ∃ out, encCode (dFunc f) = .ok out := by
  obtain ⟨_, _, -, -, -, h⟩ := encCode_d_eq f hbound
  exact ⟨_, h⟩

/-- **Bound use 2:** the `encSection 10` frame on the code vector, which needs
`dBound f + 14 < 2 ^ 32`. -/
theorem encCodeSection_d_ok (f : DFn) (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ co, encVec encCode (dMod f).funcs = .ok co ∧ co.length ≤ dBound f + 14 ∧
      encSection 10 (dMod f).funcs.length co = .ok ([10] ++ encU co.length ++ co) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encCodeSection_d_ok f hbound

/-- **The production encoder succeeds on the declared-locals profile.** No locals-limit
hypothesis is needed. -/
theorem dMod_encodeModule_ok (f : DFn) (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ bs, encodeModule? (dMod f) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DEncode.encodeModule_ok f hbound

/-! ## Composition -/

/-- **Bounded encoder → byte decompile**, for the whole declared-locals profile. -/
theorem dMod_encode_decompileBytes (f : DFn) (hnl : f.nl ≤ Decode.maxLocals)
    (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ bs, encodeModule? (dMod f) = .ok bs ∧
      Wax.Full.Decompile.Convert.decompileBytes ⟨bs.toArray⟩ =
        .ok (xtreesAstL [("run", f.toX)]) :=
  (dMod_encodeModule_ok f hbound).imp fun _ h =>
    ⟨h, decompileBytes_of_encoded_decompile (decompile_d f) (dMod_withinLocalsLimit f hnl) h⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
