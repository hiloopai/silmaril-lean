module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # The SIMD value lane: vector operations and `v128::` intrinsics

The SIMD value intrinsics of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). The SIMD memory accesses
(`m.loadv128(p)`, …) are the memory lane's.

| Surface form | Upstream | Here |
| --- | --- | --- |
| `v.add_i32x4(w)`, `v.shl_i32x4(n)`, `v.all_true_i8x16()`, `x.splat_f32x4()`, … | `type_simd_vector_op_call` | `elabMethod` |
| `v.extract_lane_s_i8x16(k)`, `v.replace_lane_f64x2(k, x)`, `a.shuffle_i8x16(k₀, …, k₁₅, b)` | the same, with leading lane immediates | `elabMethod` |
| `v128::i32x4(1, 2, 3, 4)`, …, `v128::bitselect(a, b, c)` | `type_simd_free_intrinsic_call` | `elabFree` |

## The op table

`Kind` names one vector instruction of the target syntax (`Target.VecUnOp`, …). `Kind.all`
enumerates the valid ones exactly as `src/lib-wasm/simd.ml` does (`unops`, `binops`,
`ternops`, and the shift, test, bitmask, splat, extract, replace and shuffle families).
`Kind.name` derives the Wax method name from the WAT mnemonic as upstream does: `A.B`
becomes `B_A`, so `i32x4.add` is `add_i32x4` and `v128.and` is `and_v128`. `Kind.ofName?`
is `Simd.classify` restricted to methods. `Kind.operands` and `Kind.result` give the
signature, receiver first, and `Kind.imm` gives the leading lane immediates.

## Typing

* **Methods.** The receiver comes first, then the lane immediates (each an integer
  literal below the bound: the lane count, or 32 for `shuffle`), then the other stack
  operands. Each operand is checked against its type; a flexible literal settles there.
* **Constants.** `v128::<shape>(…)` takes exactly the shape's lane count of numeric
  literals, optionally negated. An integer lane must fit its width, in the signed or
  unsigned range `[-2^(b-1), 2^b - 1]`; a float literal is not an integer lane. A float
  lane is any numeric literal (`1`, `-0.5`, `inf`, `-nan`, `nan:0x4`).
* **`bitselect`** takes three `v128`s.

## Receivers and shared spellings

The method names all end in a shape (`_i8x16`, …, `_v128`), so they are disjoint from
the scalar numeric methods (`rotl`, `min`, `sqrt`, …, the numeric lane's). A receiver
that elaborates to a reference is a struct whose function field has that name
(upstream's `method_is_struct_field`): `elab?` then restores the state and returns
`none`, leaving the call to the gc and calls lanes.

## Differences from upstream

* The first error aborts, as in the other lanes. Upstream recovers and reports every
  error, but it accepts and rejects the same bodies.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Simd

open Target (VecShape VecUnOp VecBinOp VecTernOp VecShiftOp VecTestOp FloatKind NarrowWidth
  SmallInt Half)

/-! ## Signatures -/

/-- `Simd.ty`: an operand or result type. -/
inductive Ty where
  | v128 | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr, Inhabited

def Ty.valType : Ty → IValType
  | .v128 => ⟨.v128, none⟩ | .i32 => Elab.i32 | .i64 => Elab.i64 | .f32 => Elab.f32
  | .f64 => Elab.f64

def shapes : List VecShape := [.i8x16, .i16x8, .i32x4, .i64x2, .f32x4, .f64x2]
def intShapes : List VecShape := [.i8x16, .i16x8, .i32x4, .i64x2]
def floatShapes : List VecShape := [.f32x4, .f64x2]
def signs : List Target.Signage := [.signed, .unsigned]
def floats : List FloatKind := [.f32, .f64]

/-- `lane_count`: also the exclusive bound of a lane index. -/
def laneCount : VecShape → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 | .f32x4 => 4 | .i64x2 | .f64x2 => 2

/-- `lane_scalar`. -/
def laneScalar : VecShape → Ty
  | .i8x16 | .i16x8 | .i32x4 => .i32 | .i64x2 => .i64 | .f32x4 => .f32 | .f64x2 => .f64

/-- The width in bits of an integer shape's lane; `none` for a float shape. -/
def laneBits : VecShape → Option Nat
  | .i8x16 => some 8 | .i16x8 => some 16 | .i32x4 => some 32 | .i64x2 => some 64
  | .f32x4 | .f64x2 => none

/-! ## Names (`unop_name`, `binop_name`, …) -/

def shapeStr : VecShape → String
  | .i8x16 => "i8x16" | .i16x8 => "i16x8" | .i32x4 => "i32x4" | .i64x2 => "i64x2"
  | .f32x4 => "f32x4" | .f64x2 => "f64x2"
def floatShape : FloatKind → String | .f32 => "f32x4" | .f64 => "f64x2"
def sgn : Target.Signage → String | .signed => "_s" | .unsigned => "_u"
def osgn : Option Target.Signage → String | some s => sgn s | none => ""
def smallIn : SmallInt → String | .i8 => "i8x16" | .i16 => "i16x8"
def smallOut : SmallInt → String | .i8 => "i16x8" | .i16 => "i32x4"
def narrowIn : NarrowWidth → String | .w8 => "i8x16" | .w16 => "i16x8" | .w32 => "i32x4"
def narrowOut : NarrowWidth → String | .w8 => "i16x8" | .w16 => "i32x4" | .w32 => "i64x2"

def unopName : VecUnOp → String
  | .neg s => "neg_" ++ shapeStr s
  | .abs s => "abs_" ++ shapeStr s
  | .sqrt f => "sqrt_" ++ floatShape f
  | .not => "not_v128"
  | .truncSat f s => "trunc_sat_" ++ floatShape f ++ sgn s ++ "_i32x4"
  | .convert f s =>
    "convert_" ++ (if f == .f64 then "low_" else "") ++ "i32x4" ++ sgn s ++ "_" ++ floatShape f
  | .extend h w s =>
    "extend_" ++ (if h == .low then "low" else "high") ++ "_" ++ narrowIn w ++ sgn s ++ "_" ++ narrowOut w
  | .promote => "promote_low_f32x4_f64x2"
  | .demote => "demote_f64x2_zero_f32x4"
  | .ceil f => "ceil_" ++ floatShape f
  | .floor f => "floor_" ++ floatShape f
  | .trunc f => "trunc_" ++ floatShape f
  | .nearest f => "nearest_" ++ floatShape f
  | .popcnt => "popcnt_i8x16"
  | .extAddPairwise s w => "extadd_pairwise_" ++ smallIn w ++ sgn s ++ "_" ++ smallOut w
  | .relaxedTrunc s => "relaxed_trunc_f32x4" ++ sgn s ++ "_i32x4"
  | .relaxedTruncZero s => "relaxed_trunc_f64x2" ++ sgn s ++ "_zero_i32x4"

def binopName : VecBinOp → String
  | .add s => "add_" ++ shapeStr s
  | .sub s => "sub_" ++ shapeStr s
  | .mul s => "mul_" ++ shapeStr s
  | .div f => "div_" ++ floatShape f
  | .min sg s => "min" ++ osgn sg ++ "_" ++ shapeStr s
  | .max sg s => "max" ++ osgn sg ++ "_" ++ shapeStr s
  | .pmin f => "pmin_" ++ floatShape f
  | .pmax f => "pmax_" ++ floatShape f
  | .avgr w => "avgr_u_" ++ smallIn w
  | .q15MulrSat => "q15mulr_sat_s_i16x8"
  | .addSat sg w => "add_sat" ++ sgn sg ++ "_" ++ smallIn w
  | .subSat sg w => "sub_sat" ++ sgn sg ++ "_" ++ smallIn w
  | .dot => "dot_i16x8_s_i32x4"
  | .eq s => "eq_" ++ shapeStr s
  | .ne s => "ne_" ++ shapeStr s
  | .lt sg s => "lt" ++ osgn sg ++ "_" ++ shapeStr s
  | .gt sg s => "gt" ++ osgn sg ++ "_" ++ shapeStr s
  | .le sg s => "le" ++ osgn sg ++ "_" ++ shapeStr s
  | .ge sg s => "ge" ++ osgn sg ++ "_" ++ shapeStr s
  | .and => "and_v128" | .or => "or_v128" | .xor => "xor_v128" | .andNot => "andnot_v128"
  | .narrow sg w => "narrow_" ++ smallOut w ++ sgn sg ++ "_" ++ smallIn w
  | .swizzle => "swizzle_i8x16"
  | .extMulLow sg w => "extmul_low_" ++ narrowIn w ++ sgn sg ++ "_" ++ narrowOut w
  | .extMulHigh sg w => "extmul_high_" ++ narrowIn w ++ sgn sg ++ "_" ++ narrowOut w
  | .relaxedSwizzle => "relaxed_swizzle_i8x16"
  | .relaxedMin s => "relaxed_min_" ++ shapeStr s
  | .relaxedMax s => "relaxed_max_" ++ shapeStr s
  | .relaxedQ15Mulr => "relaxed_q15mulr_s_i16x8"
  | .relaxedDot => "relaxed_dot_i8x16_i7x16_s_i16x8"

def ternopName : VecTernOp → String
  | .relaxedMAdd f => "relaxed_madd_" ++ floatShape f
  | .relaxedNMAdd f => "relaxed_nmadd_" ++ floatShape f
  | .relaxedLaneSelect s => "relaxed_laneselect_" ++ shapeStr s
  | .relaxedDotAdd => "relaxed_dot_i8x16_i7x16_add_s_i32x4"

/-! ## The op table (`Simd.classify`, methods) -/

/-- A vector operation written as a method. -/
inductive Kind where
  | un (op : VecUnOp)
  | bin (op : VecBinOp)
  | tern (op : VecTernOp)
  | shift (op : VecShiftOp)
  | test (op : VecTestOp)
  | bitmask (s : VecShape)
  | splat (s : VecShape)
  | extract (s : VecShape) (sg : Option Target.Signage)
  | replace (s : VecShape)
  | shuffle
  deriving DecidableEq, Repr, Inhabited

/-- The leading constant immediates (`Simd.imm`). -/
inductive Imm where
  | none
  /-- One lane index below `laneCount s`. -/
  | lane (s : VecShape)
  /-- Sixteen lane indices below 32. -/
  | shuffle
  deriving DecidableEq, Repr, Inhabited

namespace Kind

def name : Kind → String
  | un op => unopName op
  | bin op => binopName op
  | tern op => ternopName op
  | shift (.shl s) => "shl_" ++ shapeStr s
  | shift (.shr sg s) => "shr" ++ sgn sg ++ "_" ++ shapeStr s
  | test .anyTrue => "any_true_v128"
  | test (.allTrue s) => "all_true_" ++ shapeStr s
  | bitmask s => "bitmask_" ++ shapeStr s
  | splat s => "splat_" ++ shapeStr s
  | extract s sg => "extract_lane" ++ osgn sg ++ "_" ++ shapeStr s
  | replace s => "replace_lane_" ++ shapeStr s
  | shuffle => "shuffle_i8x16"

/-- `unops`. -/
def unops : List VecUnOp :=
  shapes.map .neg ++ shapes.map .abs ++ floats.map .sqrt ++ [.not, .popcnt, .promote, .demote] ++
  floats.flatMap (fun f => signs.map (.truncSat f)) ++
  floats.flatMap (fun f => signs.map (.convert f)) ++
  [Half.low, .high].flatMap (fun h => [NarrowWidth.w8, .w16, .w32].flatMap fun w =>
    signs.map (.extend h w)) ++
  floats.map .ceil ++ floats.map .floor ++ floats.map .trunc ++ floats.map .nearest ++
  [SmallInt.i8, .i16].flatMap (fun w => signs.map fun s => .extAddPairwise s w) ++
  signs.map .relaxedTrunc ++ signs.map .relaxedTruncZero

/-- `binops`. -/
def binops : List VecBinOp :=
  let smalls : List SmallInt := [.i8, .i16]
  let narrows : List NarrowWidth := [.w8, .w16, .w32]
  let intMinMax : List VecShape := [.i8x16, .i16x8, .i32x4]
  let cmps : List (Option Target.Signage × VecShape) :=
    intShapes.map (some .signed, ·) ++ intMinMax.map (some .unsigned, ·) ++ floatShapes.map (none, ·)
  shapes.map .add ++ shapes.map .sub ++ [.i16x8, .i32x4, .i64x2, .f32x4, .f64x2].map .mul ++
  floats.map .div ++
  signs.flatMap (fun s => intMinMax.map (.min (some s))) ++ floatShapes.map (.min none) ++
  signs.flatMap (fun s => intMinMax.map (.max (some s))) ++ floatShapes.map (.max none) ++
  floats.map .pmin ++ floats.map .pmax ++ smalls.map .avgr ++ [.q15MulrSat, .dot] ++
  signs.flatMap (fun s => smalls.map (.addSat s)) ++ signs.flatMap (fun s => smalls.map (.subSat s)) ++
  shapes.map .eq ++ shapes.map .ne ++
  cmps.map (fun (s, sh) => .lt s sh) ++ cmps.map (fun (s, sh) => .gt s sh) ++
  cmps.map (fun (s, sh) => .le s sh) ++ cmps.map (fun (s, sh) => .ge s sh) ++
  [.and, .or, .xor, .andNot, .swizzle, .relaxedSwizzle] ++
  signs.flatMap (fun s => smalls.map (.narrow s)) ++
  signs.flatMap (fun s => narrows.map (.extMulLow s)) ++
  signs.flatMap (fun s => narrows.map (.extMulHigh s)) ++
  floatShapes.map .relaxedMin ++ floatShapes.map .relaxedMax ++ [.relaxedQ15Mulr, .relaxedDot]

/-- `ternops`. -/
def ternops : List VecTernOp :=
  floats.map .relaxedMAdd ++ floats.map .relaxedNMAdd ++ shapes.map .relaxedLaneSelect ++
  [.relaxedDotAdd]

/-- Every valid vector-op method, as `Simd.table` registers them. -/
def all : List Kind :=
  unops.map un ++ binops.map bin ++ ternops.map tern ++
  intShapes.map (shift ∘ .shl) ++ signs.flatMap (fun sg => intShapes.map (shift ∘ .shr sg)) ++
  [test .anyTrue] ++ intShapes.map (test ∘ .allTrue) ++ intShapes.map bitmask ++
  shapes.map splat ++
  shapes.flatMap (fun s => match s with
    | .i8x16 | .i16x8 => [extract s (some .signed), extract s (some .unsigned)]
    | _ => [extract s none]) ++
  shapes.map replace ++ [shuffle]

/-- `Simd.classify` on a method name. -/
def ofName? (s : String) : Option Kind := all.find? (·.name == s)

/-- Whether the operation exists in WebAssembly. Upstream registers
`relaxed_laneselect` for every shape, but relaxed SIMD defines it only on the integer
shapes: upstream accepts `relaxed_laneselect_f32x4`/`_f64x2` when typing and then fails
an assertion in its encoder (`wasm_output.ml`). Here they are rejected when elaborated. -/
def exists_ : Kind → Bool
  | tern (.relaxedLaneSelect .f32x4) | tern (.relaxedLaneSelect .f64x2) => false
  | _ => true

/-- The stack operands, receiver first (`operands`). -/
def operands : Kind → List Ty
  | un _ | test _ | bitmask _ | extract .. => [.v128]
  | bin _ => [.v128, .v128]
  | tern _ => [.v128, .v128, .v128]
  | shift _ => [.v128, .i32]
  | splat s => [laneScalar s]
  | replace s => [.v128, laneScalar s]
  | shuffle => [.v128, .v128]

/-- The result (`result`). -/
def result : Kind → Ty
  | test _ | bitmask _ => .i32
  | extract s _ => laneScalar s
  | _ => .v128

def imm : Kind → Imm
  | extract s _ | replace s => .lane s
  | shuffle => .shuffle
  | _ => .none

end Kind

def Imm.count : Imm → Nat | .none => 0 | .lane _ => 1 | .shuffle => 16
/-- The exclusive bound of each lane immediate. -/
def Imm.bound : Imm → Nat | .none => 0 | .lane s => laneCount s | .shuffle => 32

/-- The `v128::` free functions (`free_member_names`). -/
inductive Free where
  | bitselect
  | const (s : VecShape)
  deriving DecidableEq, Repr, Inhabited

def Free.all : List Free := .bitselect :: shapes.map .const
def Free.member : Free → String | .bitselect => "bitselect" | .const s => shapeStr s
def Free.ofMember? (s : String) : Option Free := Free.all.find? (·.member == s)

/-! ## Literal lanes -/

/-- A lane literal: an integer or float literal, optionally negated. -/
def laneLiteral? {ι : Type} (i : Instr ι) : Option (Bool × Bool × String) :=
  match i.desc with
  | .int s => some (false, false, s)
  | .float s => some (false, true, s)
  | .unOp ⟨.neg, _⟩ b => match b.desc with
    | .int s => some (true, false, s)
    | .float s => some (true, true, s)
    | _ => none
  | _ => none

/-- `lane_in_range`: an integer lane of `b` bits, signed or unsigned. -/
def laneFits (b : Nat) (neg : Bool) (s : String) : Bool :=
  match Literal.int64? s with
  | none => false
  | some v => if neg then v ≤ 2 ^ (b - 1) else v ≤ 2 ^ b - 1

/-! ## Elaboration -/

def mk (i : Instr Loc) (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr :=
  .mk d ⟨cells, i.info⟩ i.hints

def isRef : InferredType → Bool
  | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => true
  | _ => false

/-- `type_simd_vector_op_call`, the receiver already elaborated. -/
def elabMethod (recur : Instr Loc → ElabM TypedInstr) (i f : Instr Loc) (recv' : TypedInstr)
    (meth : Ident) (k : Kind) (args : List (Instr Loc)) : ElabM TypedInstr := do
  unless k.exists_ do
    fail meth.loc s!"`{meth.desc}` has no WebAssembly instruction (relaxed SIMD defines \
      `relaxed_laneselect` on integer shapes only)"
  let nimm := k.imm.count
  let nextra := k.operands.length - 1
  unless args.length == nimm + nextra do
    fail f.info s!"This instruction expects {nimm + nextra} operand(s) but {args.length} was/were provided."
  if let t :: _ := k.operands then check recv'.info.loc (← one recv') t.valType
  let imms := args.take nimm
  for a in imms do
    match a.desc with
    | .int s =>
      unless (Literal.int64? s).any (· < k.imm.bound) do
        fail a.info s!"The lane index should be less than {k.imm.bound}."
    | _ => fail a.info "Only integer literals are allowed here."
  let imms' ← imms.mapM recur
  let stack' ← (args.drop nimm).mapM recur
  for (a, t) in stack'.zip (k.operands.drop 1) do
    check a.info.loc (← one a) t.valType
  return mk i (.call (.mk (.structGet recv' meth) ⟨#[], f.info⟩ {}) (imms' ++ stack'))
    #[← fresh (.valtype k.result.valType)]

/-- `type_simd_free_intrinsic_call`. -/
def elabFree (recur : Instr Loc → ElabM TypedInstr) (i f : Instr Loc) (ns name : Ident)
    (args : List (Instr Loc)) : ElabM TypedInstr := do
  let some fr := Free.ofMember? name.desc
    | fail f.info s!"There is no '{ns.desc}::{name.desc}' intrinsic."
  match fr with
  | .const s =>
    unless args.length == laneCount s do
      fail f.info s!"This instruction expects {laneCount s} operand(s) but {args.length} was/were provided."
    for a in args do
      match laneLiteral? a, laneBits s with
      | some (neg, false, t), some b =>
        unless laneFits b neg t do fail a.info s!"The lane value does not fit in {b} bits."
      | some (_, true, _), some b => fail a.info s!"The lane value does not fit in {b} bits."
      | some _, none => pure ()
      | none, _ => fail a.info "Only number literals are allowed here."
  | .bitselect =>
    unless args.length == 3 do
      fail f.info s!"This instruction expects 3 operand(s) but {args.length} was/were provided."
  let args' ← args.mapM recur
  if fr == .bitselect then
    for a in args' do check a.info.loc (← one a) Ty.v128.valType
  return mk i (.call (.mk (.path ns name) ⟨#[], f.info⟩ {}) args') #[← fresh (.valtype Ty.v128.valType)]

/-- Elaborate `i` if it is a SIMD value intrinsic, else `none` (with the state
unchanged). `recur` elaborates operands with the full dispatcher. -/
def elab? (recur : Instr Loc → ElabM TypedInstr) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  let .call f args := i.desc | return none
  match f.desc with
  | .path ns name =>
    if ns.desc == "v128" then return some (← elabFree recur i f ns name args)
    return none
  | .structGet recv meth =>
    let some k := Kind.ofName? meth.desc | return none
    let saved ← get
    let recv' ← recur recv
    if let [c] := recv'.info.cells.toList then
      if isRef (← getT c) then
        set saved
        return none
    return some (← elabMethod recur i f recv' meth k args)
  | _ => return none

/-- The SIMD value lane (`Elab.Lane`). -/
def lane : ElabLane where
  name := "simd"
  run hooks i := elab? hooks.elabInstr i

end Silmaril.Wasm.Wax.Full.Elab.Simd
