module

public import Silmaril.Wasm.Wax.Elab.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs

@[expose] public section

/-! # Literal-encoding agreement: definitions

The literal layer of fragment-to-full lowering commutation (obligation "Literals" of
`docs/projects/wasm/wasm-wax-fragment-inclusion.md`). It is separate from, and complementary to,
the scalar expression layer `Fragment.LowerScalar`.

The statements relate the two compilers' encodings of one numeric literal at one scalar
type. They do not cover which type each side gives the literal; that is the typing
agreement of the expression layer. The inputs are related explicitly, by the
WebAssembly text format's value relations:
* integers by `Text.UN N` (the Wax lexer's `int` token is a WAT `num`/`0x hexnum`);
* floats by `Text.FN`.
Neither compiled output is assumed equal to the other.

* fragment: `Elab.literal` (`fragLit`), which reads the text with `Elab.intValue` and
  `Text.ValuesExamples.fnCands`;
* full: `Lower.const`, then `Resolve.plain` (`Wast.intLit?`, `Resolve.floatBits`), then
  `Bridge.toCoreInstr` (`fullLitCore`); for a negation that does not fold, `Lower.negCode`
  on the operand's constant (`fullNegWrapCore`).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.Literal

open Silmaril.Wasm

/-- A Core integer type as a full AST type. -/
def intFull : IntType → Full.ValType
  | .i32 => .i32 | .i64 => .i64

/-- A Core float type as a full AST type. -/
def floatFull : FloatType → Full.ValType
  | .f32 => .f32 | .f64 => .f64

/-- One full text instruction, resolved and bridged to Core. -/
def litInstrCore (env : Resolve.Env) (ls : Resolve.Labels) (i : Target.TInstr) :
    Option Wasm.Instr :=
  match Resolve.plain env ls i with
  | .ok b => (Bridge.toCoreInstr b).toOption
  | .error _ => none

/-- The full compiler's constant for literal text `lit` at type `t`, in Core. -/
def fullLitCore (env : Resolve.Env) (ls : Resolve.Labels) (t : Full.ValType) (lit : String) :
    Option Wasm.Instr :=
  (Lower.const t lit).toOption.bind (litInstrCore env ls)

/-- The full compiler's code for `-lit` when `Lower.negFits` rejects folding: `negCode` on
the operand's constant, in Core. -/
def fullNegWrapCore (env : Resolve.Env) (ls : Resolve.Labels) (t : Full.ValType) (lit : String) :
    Option (List Wasm.Instr) := do
  let c ← (Lower.const t lit).toOption
  let code ← (Lower.negCode t [c]).toOption
  code.mapM (litInstrCore env ls)

/-- The fragment compiler's code for a literal, if elaboration succeeds, with the state. -/
def fragLit (t : Wasm.ValType) (isFloat : Bool) (text : String) (neg : Bool) (env : Elab.Env)
    (st : Elab.St) : Option (Elab.Code × Elab.St) :=
  (((Elab.literal t isFloat text neg).run env).run st).toOption

end Silmaril.Wasm.Wax.Full.Fragment.Literal
