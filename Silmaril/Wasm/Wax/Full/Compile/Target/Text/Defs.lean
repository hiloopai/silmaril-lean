module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs

@[expose] public section

/-! # Wax full lowering: the text instance

`Ast.Text` of `src/lib-wasm/ast.mli` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/ast.mli)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): the spelling the lowering from
Wax produces (`to_wasm.ml`), and the one the WAT printer (`output.ml`) and the
resolver to the binary instance (`text_to_binary.ml`) consume.

* An index is a number or a symbolic identifier (`$x`, without the `$`).
* A block carries an optional label.
* A type use is an optional type index and an optional inline function type.
* A value-type alias is the alias's name.
* Scalar and `v128` constants are kept as their literal text, tagged with their type
  or shape; the resolver parses them.

Source locations are not modelled, so the WAT-only module-level wrappers that carry
them (`Module_if_annotation`, `Feature_annotation`) are left to the conditional
compilation and feature tracks.
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- `idx_desc`: a numeric or symbolic index. -/
inductive TIdx where
  | num (n : Nat)
  | id (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- A scalar constant as written: `Const of (string, string, string, string) op`. -/
inductive TConst where
  | i32 (lit : String) | i64 (lit : String) | f32 (lit : String) | f64 (lit : String)
  deriving Repr, DecidableEq, Inhabited

/-- `Wax_utils.V128.t`: a `v128.const` as its shape and lane literals. -/
structure TV128 where
  shape : VecShape
  lanes : List String
  deriving Repr, DecidableEq, Inhabited

/-- The text instance's types: symbolic indices, aliases named by a string. -/
abbrev TValType := ValType TIdx String
abbrev TFuncType := FuncType TIdx String

/-- `typeuse = idx option * functype option`. -/
abbrev TTypeUse := Option TIdx × Option TFuncType

namespace Text

/-- `cond`: the condition of a `(@if …)` annotation (kept, not evaluated). -/
inductive CmpOp where
  | eq | ne | lt | gt | le | ge
  deriving Repr, DecidableEq, Inhabited

inductive Cond where
  | var (name : String)
  /-- A string condition, as bytes: upstream conditions are OCaml strings, and a `\xNN`
  escape can make them invalid UTF-8. -/
  | string (bytes : List UInt8)
  /-- A version, with OCaml `int` components: the reference compiler accepts a hex
  component in `[2^62, 2^63)` and wraps it to a negative number. -/
  | version (major minor patch : Int)
  | and (cs : List Cond)
  | or (cs : List Cond)
  | not (c : Cond)
  | cmp (op : CmpOp) (a b : Cond)
  deriving Repr, Inhabited

end Text

/-- `Ast.Text`. -/
abbrev Spelling.text : Spelling where
  Idx := TIdx
  Label := Option String
  TypeUse := TTypeUse
  Alias := String
  Const := TConst
  V128 := TV128
  Cond := Text.Cond
  TextOnly := Unit

/-- Instructions of the text instance. -/
abbrev TInstr := Instr Spelling.text

end Silmaril.Wasm.Wax.Full.Target
