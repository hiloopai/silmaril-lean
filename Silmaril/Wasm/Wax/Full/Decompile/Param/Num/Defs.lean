module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

/-! # Exported numeric constants of every scalar type

`constModule t c` is the module with one final function type `[] → [t]` and one function of that
type, exported as `run`, whose body is the single constant instruction `c`. It has no other
sections. The profiles are structural: one module for each type and bit pattern.

* `constI64 b`: `i64.const b`, for every `b : BitVec 64`;
* `constF32 b`: `f32.const b`, for every `b : BitVec 32`, including every NaN payload,
  infinities and signed zeros;
* `constF64 b`: `f64.const b`, for every `b : BitVec 64`.

The `i32` member is the existing `constI32` (`constI32_eq`). `constModuleAst wt lit` is the
expected Wax AST, with result type `wt` and body literal `lit`, stated from the production
helpers' outputs. `constModuleText w lit` is its rendered source.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The exported `() → t` module returning the constant instruction `c`. -/
def constModule (t : Silmaril.Wasm.ValType) (c : Silmaril.Wasm.Instr) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [t]⟩⟩]⟩]
    funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [c]]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- Its expected Wax AST, with result type `wt` and body literal `lit`. -/
def constModuleAst (wt : ValType) (lit : Instr Loc) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [wt]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [wt]⟩) (none, [lit]) [Convert.stringAttr "export" "run"])]

/-- `i64.const b`, exported. -/
abbrev constI64 (b : BitVec 64) : Silmaril.Wasm.Module := constModule (.num (.int .i64)) (.intConst .i64 b)

/-- `f32.const b`, exported (bits taken as is: every NaN payload, infinities, signed zeros). -/
abbrev constF32 (b : BitVec 32) : Silmaril.Wasm.Module :=
  constModule (.num (.float .f32)) (.floatConst .f32 b)

/-- `f64.const b`, exported. -/
abbrev constF64 (b : BitVec 64) : Silmaril.Wasm.Module :=
  constModule (.num (.float .f64)) (.floatConst .f64 b)

/-- A literal of description `d`, under `-` when `neg`. -/
def signed (neg : Bool) (d : InstrDesc Loc) : Instr Loc :=
  if neg then Convert.mk (.unOp (Convert.L .neg) (Convert.mk d)) else Convert.mk d

/-- `e` ascribed the value type `t`. -/
def ascribed (t : ValType) (e : Instr Loc) : Instr Loc := Convert.mk (.cast e (.ascribed t))

/-- The text of `signed neg _` over a literal with text `s`. -/
def signedText (neg : Bool) (s : String) : String := if neg then "-" ++ s else s

/-- The sign bit of a float with `e + m` exponent and mantissa bits. -/
def floatNeg (e m : Nat) (b : Nat) : Bool := b / 2 ^ (e + m) % 2 == 1

/-- The magnitude text of a float. -/
def floatMag (e m : Nat) (b : Nat) : String := Convert.floatMagnitude e m (b % 2 ^ (e + m))

/-- The rendered source of the exported constant module with result type named `w` and body
literal text `lit`. -/
def constModuleText (w lit : String) : String :=
  "type t_0 = fn() -> " ++ w ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> " ++ w ++ " {\n    " ++
    lit ++ ";\n}\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param
