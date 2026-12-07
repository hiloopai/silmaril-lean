module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs

@[expose] public section

/-! # The lowered float-constant module, its Wax `.plain` text and its reader tree, both widths

For `t : FloatType` and `b : BitVec t.width`:
* `floatLowered t b`: the zero-parameter, single-function lowered module. Its type field is
  `$t_0 = (func (result T))`, and its function `$f_0` is exported as `"run"` with body
  `[.const (fconst t b)]`. For `t = .f32` it is `F32ModuleLower.constF32Lowered (f32Text b)`
  (`floatLowered_f32`).
* `floatWatText t b`: its text. That is the header lines from the production layout functions,
  then `lineText 1 t b`, then `)`.
* `floatWaxTree t b`: the identifier-form S-expression of that text.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine Silmaril.Formats.SExpEncoding

/-- The text value type of a float type. -/
def fval : Silmaril.Wasm.FloatType → Target.TValType
  | .f32 => .f32
  | .f64 => .f64

/-- The word of a float type. -/
def fword : Silmaril.Wasm.FloatType → String
  | .f32 => "f32"
  | .f64 => "f64"

/-- The type field's entries. -/
def floatTypes (t : Silmaril.Wasm.FloatType) : Target.RecType TIdx String :=
  #[(some "t_0",
    { typ := .func { params := #[], results := #[fval t] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The function's type use. -/
def floatTypeUse (t : Silmaril.Wasm.FloatType) : TTypeUse :=
  (some (.id "t_0"), some { params := #[], results := #[fval t] })

/-- The lowered float-constant module. -/
def floatLowered (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) : Target.Text.Module :=
  { name := none
    fields := [.types (floatTypes t),
      .func (some "f_0") (floatTypeUse t) [] [.const (fconst t b)] ["run"] none] }

/-- The header lines. -/
def floatHeader (t : Silmaril.Wasm.FloatType) : List Wat.Line :=
  Wat.recLines 0 (floatTypes t) ++
    Wat.funcHeadLines 0 ("func" :: Wat.optId (some "f_0") ++ Wat.exportToks ["run"] ++
      ((floatTypeUse t).1.map fun i => [Wat.paren ["type", Wat.idx i]]).getD [])
      (Wat.sigItems (floatTypeUse t)) ++
    Wat.fillLines 1 []

/-- The header, rendered. -/
def floatHeaderText (t : Silmaril.Wasm.FloatType) : String :=
  String.join ((floatHeader t).map fun l => l.render ++ "\n")

/-- The module text. -/
def floatWatText (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) : String :=
  floatHeaderText t ++ lineText 1 t b ++ ")\n"

/-- The type field's tree. -/
def floatTypeTree (t : Silmaril.Wasm.FloatType) : SExp :=
  listOf [.atom (.sym "type"), .atom (.id "t_0"),
    listOf [.atom (.sym "func"), listOf [.atom (.sym "result"), .atom (.sym (fword t))]]]

/-- The function field's items before its body. -/
def floatFuncHead (t : Silmaril.Wasm.FloatType) : List SExp :=
  [.atom (.sym "func"), .atom (.id "f_0"),
    listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])],
    listOf [.atom (.sym "type"), .atom (.id "t_0")],
    listOf [.atom (.sym "result"), .atom (.sym (fword t))]]

/-- The body atoms. -/
def floatBodyToks (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) : List SExp :=
  [.atom (.sym (fconstKw t)), .atom (.sym (FloatSpellingPrinter.spelling t b))]

/-- The identifier-form document of the module text. -/
def floatWaxTree (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) : SExp :=
  doc [floatTypeTree t, listOf (floatFuncHead t ++ floatBodyToks t b)]

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstWat
