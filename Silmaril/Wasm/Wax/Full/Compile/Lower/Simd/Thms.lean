module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Simd.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs

@[expose] public section

/-! # Laws of the SIMD value lane

* **The method table is lossless.** Each of the 234 ops reads back from its name
  (`Kind.ofName?`), so the names are pairwise distinct. Each `v128::` member reads back too.
* **Shared spellings.** No vector-op name is one of upstream's scalar numeric methods
  (`is_unary_op_method`, `type_binary_intrinsic_call`: the numeric lane's) or one of its
  SIMD memory methods (the memory lane's). So the dispatch order between these lanes does
  not change which lane owns a call.
* **Lowering is lossless.** The target instruction determines the op and its lane index
  (`ofInstr?_instr`). A constant keeps its lanes' text (`freeInstr_const`).
* **Soundness on the SIMD profile.** Every op that exists (`Kind.exists_`) has an opcode in
  the target encoder (`Binary.vecUnOpCode`, …). The other two are the upstream entries
  without an instruction, which elaboration rejects.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Simd

open Target
open Elab.Simd (Kind Free)

theorem Kind.ofName?_name : ∀ k ∈ Kind.all, Kind.ofName? k.name = some k := by
  have h : (Kind.all.all fun k => Kind.ofName? k.name == some k) = true := by decide +kernel
  simpa using h

theorem Free.ofMember?_member : ∀ fr ∈ Free.all, Free.ofMember? fr.member = some fr := by
  decide

/-- Upstream's scalar numeric method names (`is_unary_op_method`, the binary intrinsics,
and `length`). -/
def scalarMethods : List String :=
  ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor", "trunc",
   "nearest", "sqrt", "to_bits", "from_bits", "rotl", "rotr", "copysign", "min", "max", "length"]

/-- Upstream's SIMD memory method names (`Simd.mem_method_names`). -/
def simdMemMethods : List String :=
  ["loadv128", "load8x8_s", "load8x8_u", "load16x4_s", "load16x4_u", "load32x2_s",
   "load32x2_u", "load32_zero", "load64_zero", "storev128", "load8_splat", "load16_splat",
   "load32_splat", "load64_splat", "load8_lane", "load16_lane", "load32_lane", "load64_lane",
   "store8_lane", "store16_lane", "store32_lane", "store64_lane"]

theorem names_disjoint :
    ∀ k ∈ Kind.all, k.name ∉ scalarMethods ∧ k.name ∉ simdMemMethods := by
  have h : (Kind.all.all fun k => !scalarMethods.contains k.name && !simdMemMethods.contains k.name)
      = true := by decide +kernel
  simpa using h

theorem ofInstr?_instr (k : Kind) (lane : Nat) (h : k ≠ .shuffle) :
    ofInstr? (instr k [lane]) = some (k, if k.imm.count = 1 then [lane] else []) := by
  cases k <;> first | exact absurd rfl h | rfl

theorem freeInstr_const (s : VecShape) (lanes : List String) :
    freeInstr (.const s) lanes = .vecConst ⟨s, lanes⟩ := rfl

theorem encodable : ∀ k ∈ Kind.all, k.exists_ = true →
    (match k with
      | .un op => (Binary.vecUnOpCode op).isSome
      | .bin op => (Binary.vecBinOpCode op).isSome
      | .tern op => (Binary.vecTernOpCode op).isSome
      | .shift op => (Binary.vecShiftCode op).isSome
      | .test op => (Binary.vecTestCode op).isSome
      | .bitmask s => (Binary.vecBitmaskCode s).isSome
      | .extract s sg => (Binary.vecExtractCode s sg).isSome
      | .splat _ | .replace _ | .shuffle => true) = true := by
  have h : (Kind.all.all fun k => !k.exists_ ||
      (match k with
        | .un op => (Binary.vecUnOpCode op).isSome
        | .bin op => (Binary.vecBinOpCode op).isSome
        | .tern op => (Binary.vecTernOpCode op).isSome
        | .shift op => (Binary.vecShiftCode op).isSome
        | .test op => (Binary.vecTestCode op).isSome
        | .bitmask s => (Binary.vecBitmaskCode s).isSome
        | .extract s sg => (Binary.vecExtractCode s sg).isSome
        | .splat _ | .replace _ | .shuffle => true)) = true := by decide +kernel
  intro k hk he
  have := List.all_eq_true.mp h k hk
  simpa [he] using this

end Silmaril.Wasm.Wax.Full.Lower.Simd
