module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # The numeric lane of the lowering: scalar method intrinsics

The lowering counterpart of `Elab.Methods`, from the method arms of `instruction` in
`src/lib-conversion/to_wasm.ml` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). A
scalar method on a value receiver (`receiver_is_value`) becomes its instruction at the
receiver's type: `clz`…`sqrt` as unary operators, `to_bits`/`from_bits` as
reinterpretations, `rotl`/`rotr`/`min`/`max`/`copysign` as binary operators. Every other
call is declined.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Methods

open Target Elab Lower

/-- The instruction of a numeric method intrinsic at its receiver's type. -/
def methodInstr (m : String) (ty : ValType) : Option TInstr :=
  let iu (o : IntUnOp) : Option TInstr := match ty with
    | .i32 => some (.unOp (.i32 o)) | .i64 => some (.unOp (.i64 o)) | _ => none
  let fu (o : FloatUnOp) : Option TInstr := match ty with
    | .f32 => some (.unOp (.f32 o)) | .f64 => some (.unOp (.f64 o)) | _ => none
  let ib (o : IntBinOp) : Option TInstr := match ty with
    | .i32 => some (.binOp (.i32 o)) | .i64 => some (.binOp (.i64 o)) | _ => none
  let fb (o : FloatBinOp) : Option TInstr := match ty with
    | .f32 => some (.binOp (.f32 o)) | .f64 => some (.binOp (.f64 o)) | _ => none
  match m, ty with
  | "clz", _ => iu .clz | "ctz", _ => iu .ctz | "popcnt", _ => iu .popcnt
  | "extend8_s", _ => iu (.extendS .w8) | "extend16_s", _ => iu (.extendS .w16)
  | "abs", _ => fu .abs | "ceil", _ => fu .ceil | "floor", _ => fu .floor
  | "trunc", _ => fu .trunc | "nearest", _ => fu .nearest | "sqrt", _ => fu .sqrt
  | "to_bits", .f32 => some (.unOp (.i32 .reinterpret))
  | "to_bits", .f64 => some (.unOp (.i64 .reinterpret))
  | "from_bits", .i32 => some (.unOp (.f32 .reinterpret))
  | "from_bits", .i64 => some (.unOp (.f64 .reinterpret))
  | "rotl", _ => ib .rotl | "rotr", _ => ib .rotr
  | "min", _ => fb .min | "max", _ => fb .max | "copysign", _ => fb .copySign
  | _, _ => none


def numericMethods : List String :=
  ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor", "trunc",
   "nearest", "sqrt", "to_bits", "from_bits", "rotl", "rotr", "min", "max", "copysign"]

def lowerLane (h : LowerHooks) (i : TypedInstr) : LowerM (Option (List TInstr)) := do
  let t ← read
  match i.desc with
  | .call ⟨.structGet recv meth, _, _⟩ args =>
    if !numericMethods.contains meth.desc then return none
    match t.valType? recv with
    | some (.ref _) => return none
    | _ =>
      let rc ← h.lowerInstr recv
      let ac := (← args.mapM h.lowerInstr).flatten
      let ty ← operandType recv
      let some op := methodInstr meth.desc ty
        | throw s!"no instruction for `{meth.desc}` at this type"
      return some (rc ++ ac ++ [op])
  | _ => return none

def lane : LowerLane := ⟨"numeric methods", lowerLane⟩

end Silmaril.Wasm.Wax.Full.Lower.Methods
