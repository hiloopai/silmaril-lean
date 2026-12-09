module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.IntOps.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IntOps.Defs

/-! # Executable regression tests: decompiling direct calls

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs. The
sample module has four types:

* `t_0 = (i32, i64) → i64`, an asymmetric parameter list;
* `t_1 = () → i32`;
* `t_2 = () → (i32, i32)`, with two results;
* `t_3 = ()`, with no results.

The functions are `f_0 : t_0`, `f_1 : t_1`, `f_2 : t_2`, `f_3 : t_3`, then one caller whose body
is under test. The guards check four things:

* **Argument order and zero arguments.** The body `call f_1; <(-3 : i64).rotl(x_1)>; call f_0`
  decompiles to exactly `f_0(f_1(), (-3 : i64).rotl(x_1))`, as `reifiedCallWax` predicts. That is a
  zero-argument call as the first operand, and a constant-tree operand of the other type
  second. The swapped operand order is a different expression.
* **Self-call.** A direct call to the caller itself decompiles as a call; there is no acyclicity
  requirement.
* **The single-result restriction is not vacuous.** In these two samples, a call to the
  two-result `f_2` and a call to the zero-result `f_3` each give a caller body of two statements
  rather than one inline call expression. Only these samples are checked; no general claim is
  made about how production decompiles zero-result or multi-result calls. `reifies_call` does
  not cover them.
* **Value-typed control.** A `block (result i32)` under `+`, a block as a call operand, an
  `if (result i32)` and nested blocks each decompile to the inline expressions `reifies_block`
  and `reifies_if` predict. A block that branches to its own label gets a label, which
  `Reifies` excludes.
* **The float unary hazard is real.** Over a local, `f32.sqrt` decompiles to the one expression
  `x_0.sqrt()`; over a literal, production hoists the literal and gives two statements. So float
  unary operators are not unconditionally inline, and `Reifies` does not cover them.
* **Nested hoisting matches the prefix relation.** For `sqrt(4.0) + x_0`, `x_0 + sqrt(4.0)` and
  `sqrt(4.0) * abs(4.0)`, production's function body is exactly the prefix and then the
  expression that `reifiesP_fbin`/`reifiesP_funop` compute (`binPre`/`binArg`,
  `unPre`/`unArg`). These are the kernel-checked `exHoistLeft`, `exHoistRight` and
  `exHoistBoth` in `Reify.Thms`, run here against production.
* **The general cut, with three operands.** For a `select` and a two-argument `call` whose
  middle operand hoists, production's body is exactly `cutPre` and then the node on `cutOps`.
  There is one hole for the first operand and the middle operand's hole inside its own
  expression, in operand order. For `select`, the tags are as production writes them: condition
  first (`c ? a : b`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ReifyTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev WI := Silmaril.Wasm.Instr

def st (ps rs : List Silmaril.Wasm.NumType) : Silmaril.Wasm.SubType :=
  ⟨true, [], .func ⟨ps.map (.num ·), rs.map (.num ·)⟩⟩
def ti (n : Nat) : Silmaril.Wasm.TypeIdx := ⟨Convert.idx n⟩
def call (j : Nat) : WI := .call ⟨Convert.idx j⟩

def callees : List Silmaril.Wasm.Func :=
  [.mk (ti 0) [] [.localGet ⟨⟨1, by decide⟩⟩], .mk (ti 1) [] [.intConst .i32 7],
   .mk (ti 2) [] [.intConst .i32 1, .intConst .i32 2], .mk (ti 3) [] []]

/-- The sample module with caller `f_4` of type `t_k` and the given body. -/
def withCaller (k : Nat) (body : List WI) : Silmaril.Wasm.Module :=
  { types := [⟨[st [.int .i32, .int .i64] [.int .i64]]⟩, ⟨[st [] [.int .i32]]⟩,
      ⟨[st [] [.int .i32, .int .i32]]⟩, ⟨[st [] []]⟩]
    funcs := callees ++ [.mk (ti k) [] body] }

/-- The decompiled body of the caller `f_4`. -/
def callerBody (k : Nat) (body : List WI) : Option (List (Instr Loc)) :=
  match Convert.decompile (withCaller k body) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

def rot : CTree .i64 := .bin .rotl (.lit (BitVec.ofInt 64 (-3))) (.param 1)

def fname (j : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.funcName j)))

/-- The expected expression `f_0(f_1(), (-3 : i64).rotl(x_1))`. -/
def expected : Instr Loc := Convert.mk (.call (fname 0) [Convert.mk (.call (fname 1) []), rot.wax])

/-- The same with the operands swapped. -/
def swapped : Instr Loc := Convert.mk (.call (fname 0) [rot.wax, Convert.mk (.call (fname 1) [])])

#guard callerBody 0 ([call 1] ++ rot.code ++ [call 0]) == some [expected]
#guard !(expected == swapped)
-- Self-call: `f_4(f_1(), x_1)` inside `f_4`.
#guard callerBody 0 [call 1, .localGet ⟨⟨1, by decide⟩⟩, call 4] ==
  some [Convert.mk (.call (fname 4) [Convert.mk (.call (fname 1) []),
    Convert.mk (.get (Convert.ident (Convert.localName 1)))])]
-- Outside the restriction, on these samples: the caller body is two statements, not one call.
#guard (callerBody 1 [call 2, .intBinOp .i32 .sub]).map List.length == some 2
#guard (callerBody 1 [call 3, call 1]).map List.length == some 2

/-! ## Value-typed control -/

/-- A one-function module `f_0 : (i32, i32) → i32` with the given body. -/
def oneFn (body : List WI) : Silmaril.Wasm.Module :=
  { types := [⟨[st [.int .i32, .int .i32] [.int .i32]]⟩], funcs := [.mk (ti 0) [] body] }

def oneBody (body : List WI) : Option (List (Instr Loc)) :=
  match Convert.decompile (oneFn body) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

def bt32 : Silmaril.Wasm.BlockType := .value (.num (.int .i32))
def g (k : Nat) : WI := .localGet ⟨Convert.idx k⟩
def x (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))
def do32 (e : Instr Loc) : Instr Loc :=
  Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ (Convert.L [e]))

#guard oneBody [.block bt32 [g 0], g 1, .intBinOp .i32 .add] == some [binBody .add (do32 (x 0)) (x 1)]
#guard oneBody [.block bt32 [g 1], g 0, call 0] ==
  some [Convert.mk (.call (fname 0) [do32 (x 1), x 0])]
#guard oneBody [g 0, .if_ bt32 [.intConst .i32 1] [g 1]] ==
  some [Convert.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ (x 0)
    (Convert.L [litWax .i32 1]) (some (Convert.L [x 1])))]
#guard oneBody [.block bt32 [.block bt32 [g 0]], .intConst .i32 2, .intBinOp .i32 .mul] ==
  some [binBody .mul (do32 (do32 (x 0))) (litWax .i32 2)]
-- A branch to the block's own label: the block gets a label, so it is not the `reifies_block` shape.
#guard !(oneBody [.block bt32 [g 0, .br ⟨0, by decide⟩]] == some [do32 (x 0)])

/-! ## The float unary folding hazard -/

/-- A one-function module `f_0 : (f32) → f32` with the given body. -/
def oneF32 (body : List WI) : Silmaril.Wasm.Module :=
  { types := [⟨[st [.float .f32] [.float .f32]]⟩], funcs := [.mk (ti 0) [] body] }

def oneF32Len (body : List WI) : Option Nat :=
  match Convert.decompile (oneF32 body) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b.length
    | _ => none
  | .error _ => none

#guard oneF32Len [g 0, .floatUnOp .f32 .sqrt] == some 1
#guard oneF32Len [.floatConst .f32 0x40800000#32, .floatUnOp .f32 .sqrt] == some 2

/-! ## Nested hoisting against the prefix relation -/

def oneF32Body (body : List WI) : Option (List (Instr Loc)) :=
  match Convert.decompile (oneF32 body) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

def lit4 : WI := .floatConst .f32 0x40800000#32
def lit4W : Instr Loc := floatWax .f32 0x40800000#32
def sqrtW : Instr Loc := funopWax .sqrt (unArg lit4W)

-- `sqrt(4.0) + x_0`: the first operand's prefix only.
#guard oneF32Body [lit4, .floatUnOp .f32 .sqrt, g 0, .floatBinOp .f32 .add] ==
  some (binPre (unPre [] lit4W) sqrtW [] ++ [fbinWax .add (binArg sqrtW []) (x 0)])
-- `x_0 + sqrt(4.0)`: the cascade, `x_0` becomes a statement.
#guard oneF32Body [g 0, lit4, .floatUnOp .f32 .sqrt, .floatBinOp .f32 .add] ==
  some (binPre [] (x 0) (unPre [] lit4W) ++ [fbinWax .add (binArg (x 0) (unPre [] lit4W)) sqrtW])
-- `sqrt(4.0) * abs(4.0)`: both prefixes.
#guard oneF32Body [lit4, .floatUnOp .f32 .sqrt, lit4, .floatUnOp .f32 .abs,
    .floatBinOp .f32 .mul] ==
  some (binPre (unPre [] lit4W) sqrtW (unPre [] lit4W) ++
    [fbinWax .mul (binArg sqrtW (unPre [] lit4W)) (funopWax .abs (unArg lit4W))])
-- Non-vacuity: dropping the cascade (keeping `x_0` explicit) is not production's output.
#guard !(oneF32Body [g 0, lit4, .floatUnOp .f32 .sqrt, .floatBinOp .f32 .add] ==
  some [lit4W, fbinWax .add (x 0) sqrtW])

/-! ## The general cut against production, three operands -/

/-- A one-function module `f_0 : (f32, f32) → f32` with the given body. -/
def twoF32 (body : List WI) : Silmaril.Wasm.Module :=
  { types := [⟨[st [.float .f32, .float .f32] [.float .f32]]⟩], funcs := [.mk (ti 0) [] body] }

def twoF32Body (body : List WI) : Option (List (Instr Loc)) :=
  match Convert.decompile (twoF32 body) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

/-- The converted operands `x_0`, `sqrt(4.0)` (hoisting its literal) and `x_1`. -/
def mid : List Convert.Conv :=
  [([], x 0, []), (unPre [] lit4W, sqrtW, []), ([], x 1, [])]

def c1 : Instr Loc := litWax .i32 1
def midSel : List Convert.Conv :=
  [([], x 0, []), (unPre [] lit4W, sqrtW, []), ([], c1, [])]

-- `select(x_0, sqrt(4.0), 1)`: `x_0` becomes a statement and the condition is written first.
#guard twoF32Body [g 0, lit4, .floatUnOp .f32 .sqrt, .intConst .i32 1, .select none] ==
  some (cutPre false midSel ++
    [selectWax ((cutOps false midSel).getD 2 Convert.hole) ((cutOps false midSel).getD 0 Convert.hole)
      ((cutOps false midSel).getD 1 Convert.hole)])
-- `f_0(x_0, sqrt(4.0))` inside `f_0`: `x_0` becomes a statement, read back through a hole.
def midCall : List Convert.Conv := [([], x 0, []), (unPre [] lit4W, sqrtW, [])]
#guard twoF32Body [g 0, lit4, .floatUnOp .f32 .sqrt, call 0] ==
  some (cutPre false midCall ++ [Convert.mk (.call (fname 0) (cutOps false midCall))])
-- The predicted pieces, spelled out: two statements, then a hole and the hoisted operand's hole.
#guard cutPre false midCall == [x 0, lit4W]
#guard cutOps false midCall == [Convert.hole, funopWax .sqrt Convert.hole]
-- Zero prefixes: nothing is emitted.
#guard cutPre false [([], x 0, []), ([], x 1, [])] == [] &&
  cutOps false [([], x 0, []), ([], x 1, [])] == [x 0, x 1]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ReifyTests
