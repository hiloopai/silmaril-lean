module

public import Silmaril.Wasm.Wax.Full.Elab.Numeric.Defs

@[expose] public section

/-! # The numeric lane: conversions (`as`)

The numeric part of `type_cast`, `cast` and `signed_cast` in `src/lib-wax/typing.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). A conversion's result has the
target type. A flexible operand is settled as the conversion needs:

* `e as t` with a plain numeric target folds a still-flexible literal to the target:
  - `number` and `int` to `i32` or `i64`;
  - `number` and `float` to a float type;
  - `largeInt` to `i64` (for an `i32` target it wraps) or to the float target.

  A committed value converts only within its family. `f32` and `f64` convert to each
  other (promote, demote); `i64` converts to `i32` (wrap); the same type is the
  identity. `i32 as i64` needs a signedness and is rejected, as are `int` to float and
  `float` to integer.
* `e as t_s`, `e as t_u` (and `_strict`) are signed conversions:
  - `number`/`int` to `i64` or a float settle the operand at `i32` (extend, convert);
  - `largeInt` to a float settles it at `i64`;
  - `number`, `largeInt` or `float` to an integer is a truncation from `f64`;
  - `int` to `i32` has no conversion;
  - a float to a float target has no signedness.

Reference targets and reference or packed operands belong to the gc and memory lanes and
are reported here.
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- `cast` for a numeric or `v128` target: whether the conversion exists, settling a
flexible operand. -/
def castNumeric (loc : Loc) (c : Cell) (target : ValType) : ElabM Bool := do
  let t ← getT c
  let set (v : IValType) : ElabM Bool := do setT c (.valtype v); pure true
  match t, target with
  | .number, .i32 | .int, .i32 => set i32
  | .number, .i64 | .int, .i64 => set i64
  | .number, .f32 | .float, .f32 => set f32
  | .number, .f64 | .float, .f64 => set f64
  | .largeInt, .i32 | .largeInt, .i64 => set i64
  | .largeInt, .f32 => set f32
  | .largeInt, .f64 => set f64
  | .unknown, _ | .error, _ => pure true
  | .valtype v, tgt => match v.typ, tgt with
    | .f32, .f32 | .f32, .f64 | .f64, .f32 | .f64, .f64
    | .i32, .i32 | .i64, .i32 | .i64, .i64 | .v128, .v128 => pure true
    | .ref _, _ => fail loc "a reference cannot be converted to a number"
    | _, _ => pure false
  -- A plain cast of a narrow packed read has no signedness (`cast`: rejected).
  | .int8, _ | .int16, _ => pure false
  | .null, _ | .unknownRef, _ => fail loc "a reference cannot be converted to a number"
  | _, _ => pure false

/-- `signed_cast`. -/
def castSigned (loc : Loc) (c : Cell) (target : NumType) : ElabM Bool := do
  let t ← getT c
  let set (v : IValType) : ElabM Bool := do setT c (.valtype v); pure true
  match t, target with
  | .number, .i64 | .number, .f32 | .number, .f64
  | .int, .i64 | .int, .f32 | .int, .f64 => set i32
  | .largeInt, .f32 | .largeInt, .f64 => set i64
  | .largeInt, .i32 | .largeInt, .i64 | .number, .i32 => set f64
  | .float, .i32 | .float, .i64 => set f64
  | .unknown, _ | .error, _ => pure true
  | .valtype v, tgt => match v.typ, tgt with
    | .i32, .i64 | .i32, .f32 | .i32, .f64 | .i64, .f32 | .i64, .f64
    | .f32, .i32 | .f32, .i64 | .f64, .i32 | .f64, .i64 => pure true
    | .ref _, _ => fail loc "reference-to-integer conversions are elaborated by the gc lane"
    | _, _ => pure false
  -- A narrow packed read widens to `i32`/`i64` with a signedness (`signed_cast`); the
  -- memory and gc lanes fuse it into the read when lowering.
  | .int8, .i32 | .int8, .i64 | .int16, .i32 | .int16, .i64 => pure true
  | .int8, _ | .int16, _ => pure false
  | .null, _ | .unknownRef, _ => fail loc "reference-to-integer conversions are elaborated by the gc lane"
  | _, _ => pure false

def NumType.valType : NumType → ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

/-- The result cell of a numeric conversion, or an error. -/
def typeConversion (loc : Loc) (c : Cell) (typ : CastType) : ElabM Cell := do
  match typ with
  | .valtype (.ref _) | .functype .. => fail loc "reference casts are elaborated by the gc lane"
  | .valtype t => do
    let it ← resolveValType loc t
    match it.typ with
    | .ref _ => fail loc "reference casts are elaborated by the gc lane"
    | tgt =>
      unless ← castNumeric loc c tgt do fail loc "this value cannot be converted to the target type"
      fresh (.valtype it)
  | .signedtype n _ _ => do
    unless ← castSigned loc c n do fail loc "this value cannot be converted to the target type"
    fresh (.valtype ⟨NumType.valType n, none⟩)
  | .ascribed t => do
    let it ← resolveValType loc t
    check loc c it
    fresh (.valtype it)

end Silmaril.Wasm.Wax.Full.Elab
