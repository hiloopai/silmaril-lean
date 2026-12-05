module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Wax full lowering: the text spelling of the target syntax

`Spelling.text` is the counterpart of upstream's `Ast.Text` instance of
`Make_instructions` (`src/lib-wasm/ast.mli`, module `Text`) of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. It instantiates the shared target
syntax of `Target.Instr.Defs`; it does not define a second instruction type.

| Component | Upstream `Text.X` | Here |
| --- | --- | --- |
| index | `idx_desc = Num of Uint32.t \| Id of string` | `TIdx` |
| label | `name option` | `Option String` |
| type use | `idx option * functype option` | `TypeUse` |
| value-type alias | `name` | `String` |
| scalar constant | the literal's source text (`int32_t = string`, …) | `TConst` |
| `v128` constant | `Wax_utils.V128.t` (shape and literal components) | `V128Lit` |

Source locations are not modelled. Two choices follow from the shared syntax of
`Target.Instr`:
* `i8x16.shuffle` carries its lanes as an `R.V128`. Upstream keeps the 16 lane bytes
  as a raw string in both instances; here the text lanes are a `V128Lit` of shape
  `i8x16` whose components are the decimal lane numbers.
* `memory.init` and `table.init` keep upstream's per-instance operand order: the text
  instance is `(memory, data)` and `(table, elem)` as written in WAT; the resolver
  swaps them into the binary instance's `(data, memory)` and `(elem, table)`, which is
  the order `Binary.Encode` writes (upstream `text_to_binary.ml`).
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- `Text.idx_desc`: a numeric index or a symbolic `$id` (without the `$`). -/
inductive TIdx where
  | num (n : Nat)
  | id (s : String)
  deriving Repr, DecidableEq, Inhabited

/-- A type use `(type x)? (param …)* (result …)*` (upstream `Text.typeuse`). At least one
of the two parts is present in a well-formed use; the resolver rejects a use with
neither (upstream `assert false`). -/
structure TypeUse where
  idx : Option TIdx := none
  sig : Option (FuncType TIdx String) := none
  deriving Repr, DecidableEq, Inhabited

/-- A scalar constant as the literal text of its WAT immediate. -/
inductive TConst where
  | i32 (lit : String) | i64 (lit : String) | f32 (lit : String) | f64 (lit : String)
  deriving Repr, DecidableEq, Inhabited

/-- `Wax_utils.V128.t`: a `v128.const` immediate, a lane shape and one literal per lane. -/
structure V128Lit where
  shape : VecShape
  components : List String
  deriving Repr, DecidableEq, Inhabited

/-- `Ast.Text`: symbolic indices, optional labels, type uses with inline signatures,
value-type aliases by name, and constants as literal text. -/
abbrev Spelling.text : Spelling where
  Idx := TIdx
  Label := Option String
  TypeUse := Target.TypeUse
  Alias := String
  Const := TConst
  V128 := V128Lit

/-- Text-instance types. -/
abbrev TValType := ValType TIdx String
abbrev TRefType := RefType TIdx
abbrev THeapType := HeapType TIdx
abbrev TFuncType := FuncType TIdx String
abbrev TSubType := SubType TIdx String
abbrev TRecType := RecType TIdx String
abbrev TGlobalType := GlobalType TIdx String

/-- Text-instance instructions. -/
abbrev TInstr := Instr Spelling.text
abbrev TBlockType := BlockType Spelling.text

/-- The lanes of `i8x16.shuffle` in the text instance. -/
def V128Lit.shuffle (lanes : List Nat) : V128Lit :=
  ⟨.i8x16, lanes.map toString⟩

end Silmaril.Wasm.Wax.Full.Target
