module

import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms

/-! # Tests: the production encoder on the whole module `xtreesModL fs`

* `xtreesModL_encodeModule_ok` on the existing representatives `callTeeFns` and `unaryFns`
  (`XTrees.Thms`): the size guards and the encoder guard by `decide`; the locals premise `hloc`
  by concrete computation for `callTeeFns` and by `encLocals_replicate` (`DEncode.Thms`) for
  `unaryFns`, whose declared locals are uniform runs.
* The exact 93 bytes of `xtreesModL unaryFns`, kernel-checked through `.toOption` and checked
  again in the interpreter. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncodeTests

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## The bounds -/

example : (xModTypeBound callTeeFns, xModFuncBound callTeeFns, xModExportBound callTeeFns,
    xModCodeBound callTeeFns) = (33, 20, 41, 154) := by decide

example : (xModTypeBound unaryFns, xModFuncBound unaryFns, xModExportBound unaryFns,
    xModCodeBound unaryFns) = (33, 20, 41, 129) := by decide

/-! ## The locals premise -/

/-- The locals premise of one function, as a computation. -/
def locOk (ls : List Silmaril.Wasm.NumType) : Bool :=
  match encLocals (ls.map .num) with
  | .ok lb => decide (lb.length ≤ localsBound ls)
  | .error _ => false

theorem hloc_of_locOk (ls : List Silmaril.Wasm.NumType) (h : locOk ls = true) :
    ∃ lb, encLocals (ls.map .num) = .ok lb ∧ lb.length ≤ localsBound ls := by
  unfold locOk at h
  split at h
  · exact ⟨_, ‹_›, of_decide_eq_true h⟩
  · cases h

/-- The locals premise of a uniform run, from `encLocals_replicate`. -/
theorem hloc_replicate (n : Nat) (v : Silmaril.Wasm.NumType) (hn : n < 2 ^ 32) :
    ∃ lb, encLocals ((List.replicate n v).map .num) = .ok lb ∧
      lb.length ≤ localsBound (List.replicate n v) := by
  rw [List.map_replicate, encLocals_replicate n v hn]
  refine ⟨_, rfl, ?_⟩
  cases n with
  | zero => simp [localsBound]
  | succ n =>
    have := encU_length_le_five hn
    have h1 : (encU 1).length ≤ 5 := encU_length_le_five (by decide)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, List.length_append, List.length_singleton,
      localsBound, List.length_replicate] at this h1 ⊢
    omega

example : (callTeeFns.all fun p => locOk p.2.locals) = true := by decide +kernel

theorem callTeeFns_hloc : ∀ p ∈ callTeeFns, ∃ lb,
    encLocals (p.2.locals.map .num) = .ok lb ∧ lb.length ≤ localsBound p.2.locals :=
  fun p hp => hloc_of_locOk _ (List.all_eq_true.1
    (show (callTeeFns.all fun p => locOk p.2.locals) = true by decide +kernel) p hp)

theorem unaryFns_hloc : ∀ p ∈ unaryFns, ∃ lb,
    encLocals (p.2.locals.map .num) = .ok lb ∧ lb.length ≤ localsBound p.2.locals := by
  intro p hp
  simp only [unaryFns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hloc_replicate 0 (.int .i32) (by decide)
  · exact hloc_replicate 1 (.int .i64) (by decide)
  · exact hloc_replicate 1 (.int .i32) (by decide)

/-! ## The module theorem on the representatives -/

theorem callTeeFns_encodeModule_ok : ∃ bs, encodeModule? (xtreesModL callTeeFns) = .ok bs :=
  xtreesModL_encodeModule_ok callTeeFns (by decide) (by decide) (by decide) callTeeFns_hloc
    (by decide)

/-- Through the typing check instead of the encoder guard. -/
theorem unaryFns_encodeModule_ok : ∃ bs, encodeModule? (xtreesModL unaryFns) = .ok bs :=
  xtreesModL_encodeModule_ok_of_xtypesOkL unaryFns (by decide) (by decide) (by decide)
    unaryFns_hloc (by decide)

/-! ## Exact bytes -/

/-- The header; the type section (three signatures `(i32, i32) → i32`, `(i64) → i64`,
`(i32) → i32`); the function section (types 0, 1, 2); the export section (`g`, `a`, `c`); the
code section: `g` with no locals, `a` with one `i64` local (`local.get 0; i64.extend32_s;
i64.clz; local.set 1; local.get 0; local.tee 1; i64.popcnt; end`) and `c` with one `i32` local
(`local.get 0; local.tee 1; i32.const 3; call 0; i32.ctz; local.set 1; local.get 1; end`). -/
def unaryBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
   0x01, 0x11, 0x03, 0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F, 0x60, 0x01, 0x7E, 0x01, 0x7E, 0x60,
   0x01, 0x7F, 0x01, 0x7F,
   0x03, 0x04, 0x03, 0x00, 0x01, 0x02,
   0x07, 0x0D, 0x03, 0x01, 0x67, 0x00, 0x00, 0x01, 0x61, 0x00, 0x01, 0x01, 0x63, 0x00, 0x02,
   0x0A, 0x2B, 0x03,
   0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x0B,
   0x0F, 0x01, 0x01, 0x7E, 0x20, 0x00, 0xC4, 0x79, 0x21, 0x01, 0x20, 0x00, 0x22, 0x01, 0x7B,
   0x0B,
   0x11, 0x01, 0x01, 0x7F, 0x20, 0x00, 0x22, 0x01, 0x41, 0x03, 0x10, 0x00, 0x68, 0x21, 0x01,
   0x20, 0x01, 0x0B]

theorem unary_encodeModule_toOption :
    (encodeModule? (xtreesModL unaryFns)).toOption = some unaryBytes := by
  decide +kernel

theorem unary_encodeModule : encodeModule? (xtreesModL unaryFns) = .ok unaryBytes := by
  have h := unary_encodeModule_toOption
  cases he : encodeModule? (xtreesModL unaryFns) with
  | error e => rw [he] at h; cases h
  | ok bs => rw [he] at h; cases h; rfl

example : unaryBytes.length = 93 := by decide

#guard (encodeModule? (xtreesModL unaryFns)).toOption == some unaryBytes
#guard ((encodeModule? (xtreesModL callTeeFns)).toOption.map List.length) == some 99

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncodeTests
