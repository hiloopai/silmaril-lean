module

public import Silmaril.Wasm.Wax.Full.Elab.Env.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs

@[expose] public section

/-! # The numeric lane: operators

`type_arith` of `src/lib-wax/typing.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), with `check_num_concrete`,
`check_int_bin_op` and `check_float_bin_op`. Given the operand cells, these settle the
operands' flexible types and return the result cell. The operator classes are:
* `+ - *` take two operands of one numeric type; the result is that type.
* `/s /u %s %u & | ^ << >>s >>u` take integers; `/` takes floats.
* `== !=` take numbers or `eqref`s; the result is `i32`. On references this is
  `ref.eq`, which the gc lane types. Here, two references are an error.
* Signed comparisons take integers, unsigned-less ones take floats; the result is
  `i32`.
* Unary `-` and `+` keep their operand's type. `!` is `i32.eqz`/`i64.eqz` on an
  integer and `ref.is_null` on a reference, and gives an `i32`.

Two cases are not handled here:
* An operand already in error (`error`) poisons the result. Elaboration stops at the
  first error, so no such operand reaches this lane.
* The narrow packed reads (`int8`/`int16`) are the memory and gc lanes' concern.
  Here they are a mismatch, as upstream's `check_num_concrete` treats them.
-/

namespace Silmaril.Wasm.Wax.Full.Elab

open InferredType

def isI32 : InferredType → Bool | .valtype t => t.typ == .i32 | _ => false
def isI64 : InferredType → Bool | .valtype t => t.typ == .i64 | _ => false
def isF32 : InferredType → Bool | .valtype t => t.typ == .f32 | _ => false
def isF64 : InferredType → Bool | .valtype t => t.typ == .f64 | _ => false
def isIntVT (t : InferredType) : Bool := isI32 t || isI64 t
def isFloatVT (t : InferredType) : Bool := isF32 t || isF64 t
def isRefVT : InferredType → Bool | .valtype ⟨.ref _, _⟩ => true | _ => false

def mismatch {α : Type} (loc : Loc) : ElabM α := fail loc "operand types do not match the operator"

/-- `check_num_concrete`: `+ - * == !=` on numbers. -/
def checkNum (loc : Loc) (c1 c2 : Cell) : ElabM Unit := do
  let t1 ← getT c1
  let t2 ← getT c2
  if (isI32 t1 && isI32 t2) || (isI64 t1 && isI64 t2) || (isF32 t1 && isF32 t2) ||
     (isF64 t1 && isF64 t2) then pure ()
  else match t1, t2 with
  | a, .number | a, .int =>
    if isIntVT a || a == .int then mergeT c1 c2 t1
    else if (isFloatVT a || a == .float) && t2 == .number then mergeT c1 c2 t1
    else if a == .number then mergeT c1 c2 (if t2 == .int then .int else .number)
    else if a == .largeInt then mergeT c1 c2 (if t2 == .int then .valtype i64 else .largeInt)
    else mismatch loc
  | a, .float =>
    if isFloatVT a || a == .float || a == .number || a == .largeInt then
      mergeT c1 c2 (if isFloatVT a then t1 else .float)
    else mismatch loc
  | a, .largeInt =>
    if isFloatVT a || a == .float then mergeT c1 c2 t1
    else if isI64 a then mergeT c1 c2 t1
    else if a == .int then mergeT c1 c2 (.valtype i64)
    else if a == .largeInt || a == .number then mergeT c1 c2 .largeInt
    else mismatch loc
  | a, b =>
    if (a == .number || a == .int) && isIntVT b then mergeT c1 c2 t2
    else if (a == .number || a == .float || a == .largeInt) && isFloatVT b then mergeT c1 c2 t2
    else if a == .largeInt && isI64 b then mergeT c1 c2 t2
    else mismatch loc

/-- `check_int_bin_op`. -/
def checkInt (loc : Loc) (c1 c2 : Cell) : ElabM Unit := do
  let t1 ← getT c1
  let t2 ← getT c2
  if (isI32 t1 && isI32 t2) || (isI64 t1 && isI64 t2) then mergeT c1 c2 t1
  else if (isIntVT t1 || t1 == .int) && (t2 == .number || t2 == .int) then mergeT c1 c2 t1
  else if (t1 == .number || t1 == .int) && isIntVT t2 then mergeT c1 c2 t2
  else if t1 == .number && t2 == .number then mergeT c1 c2 .int
  else if isI64 t1 && t2 == .largeInt then mergeT c1 c2 t1
  else if t1 == .largeInt && isI64 t2 then mergeT c1 c2 t2
  else if (t1 == .largeInt && (t2 == .largeInt || t2 == .number || t2 == .int)) ||
          ((t1 == .number || t1 == .int) && t2 == .largeInt) then mergeT c1 c2 (.valtype i64)
  else if t1 == .number && t2 == .int then mergeT c1 c2 .int
  else mismatch loc

/-- `check_float_bin_op`. -/
def checkFloat (loc : Loc) (c1 c2 : Cell) : ElabM Unit := do
  let t1 ← getT c1
  let t2 ← getT c2
  let flexF (t : InferredType) := t == .number || t == .float || t == .largeInt
  if (isF32 t1 && isF32 t2) || (isF64 t1 && isF64 t2) then mergeT c1 c2 t1
  else if (isFloatVT t1 || t1 == .float) && flexF t2 then mergeT c1 c2 t1
  else if flexF t1 && isFloatVT t2 then mergeT c1 c2 t2
  else if (t1 == .number || t1 == .largeInt) && flexF t2 then mergeT c1 c2 .float
  else mismatch loc

def i32Cell : ElabM Cell := fresh (.valtype i32)

/-- `type_arith` for `BinOp`: returns the result cell. -/
def typeBinOp (op : Located BinOp) (c1 c2 : Cell) : ElabM Cell := do
  let loc := op.loc
  let t1 ← getT c1
  let t2 ← getT c2
  if t1.isAbstract && t2.isAbstract then
    match op.desc with
    | .add | .sub | .mul => do mergeT c1 c2 .number; pure c1
    | .div (some _) | .rem _ | .and | .or | .xor | .shl | .shr _ => do mergeT c1 c2 .int; pure c1
    | .lt (some _) | .gt (some _) | .le (some _) | .ge (some _) | .eq | .ne => do
      mergeT c1 c2 (.valtype i32); i32Cell
    | .div none => do mergeT c1 c2 .float; pure c1
    | .lt none | .gt none | .le none | .ge none => do mergeT c1 c2 (.valtype f32); i32Cell
  else if t1.isAbstract || t2.isAbstract then
    let typ := if t1.isAbstract then t2 else t1
    mergeT c1 c2 typ
    match op.desc with
    | .eq | .ne =>
      if isRefVT typ || typ == .null then fail loc "reference equality is not elaborated yet (gc lane)"
      else if isIntVT typ || isFloatVT typ || typ == .number || typ == .int ||
              typ == .largeInt || typ == .float then i32Cell
      else mismatch loc
    | .add | .sub | .mul =>
      if isIntVT typ || isFloatVT typ || typ == .number || typ == .int ||
         typ == .largeInt || typ == .float then pure c1 else mismatch loc
    | .div (some _) | .rem _ | .and | .or | .xor | .shl | .shr _ => do checkInt loc c1 c2; pure c1
    | .div none => do checkFloat loc c1 c2; pure c1
    | .lt (some _) | .gt (some _) | .le (some _) | .ge (some _) => do
      if isIntVT typ || typ == .int then pure ()
      else if typ == .number then setT c1 .int
      else if typ == .largeInt then setT c1 (.valtype i64)
      else mismatch loc
      i32Cell
    | .lt none | .gt none | .le none | .ge none => do
      if isFloatVT typ || typ == .float then pure ()
      else if typ == .number || typ == .largeInt then setT c1 .float
      else mismatch loc
      i32Cell
  else
    match op.desc with
    | .eq | .ne =>
      if isRefVT t1 || isRefVT t2 || t1 == .null || t2 == .null || t1 == .unknownRef ||
         t2 == .unknownRef then fail loc "reference equality is not elaborated yet (gc lane)"
      else do checkNum loc c1 c2; i32Cell
    | .add | .sub | .mul => do checkNum loc c1 c2; pure c1
    | .div (some _) | .rem _ | .and | .or | .xor | .shl | .shr _ => do checkInt loc c1 c2; pure c1
    | .div none => do checkFloat loc c1 c2; pure c1
    | .lt (some _) | .gt (some _) | .le (some _) | .ge (some _) => do checkInt loc c1 c2; i32Cell
    | .lt none | .gt none | .le none | .ge none => do checkFloat loc c1 c2; i32Cell

/-- `type_arith` for `UnOp`: returns the result cell. -/
def typeUnOp (op : Located UnOp) (c : Cell) : ElabM Cell := do
  let t ← getT c
  match op.desc with
  | .not =>
    match t with
    | .unknown | .error => i32Cell
    | .null | .int | .unknownRef => i32Cell
    | .number => do setT c .int; i32Cell
    | .largeInt => do setT c (.valtype i64); i32Cell
    | t => if isIntVT t || isRefVT t then i32Cell else mismatch op.loc
  | .neg | .pos =>
    match t with
    | .error => fresh .number
    | .unknown => do setT c .number; pure c
    | .int | .largeInt | .float | .number => pure c
    | t => if isIntVT t || isFloatVT t then pure c else mismatch op.loc

end Silmaril.Wasm.Wax.Full.Elab
