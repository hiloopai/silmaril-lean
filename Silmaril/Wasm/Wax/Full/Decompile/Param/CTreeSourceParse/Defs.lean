module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs

@[expose] public section

/-! # Identifier-form body tokens of a constant tree

`CTree.srcToks c` is the flat token list of the body of `ctreeLowered t c` in identifier form, in
post-order:
* `local.get $x_k` for a parameter;
* `t.const s` for a constant `lit b`, where `s = Literal.intSpelling b` is the signed decimal
  spelling of `b` (the spelling `ctreeLowered` carries);
* the operator's keyword `opKeyword t o` for a node.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- The constant keyword of an integer type. -/
def constKw : Silmaril.Wasm.IntType → String
  | .i32 => "i32.const"
  | .i64 => "i64.const"

/-- The identifier-form body tokens of a constant tree. -/
def CTree.srcToks {t : Silmaril.Wasm.IntType} : CTree t → List SExp
  | .param k => [.atom (.sym "local.get"), .atom (.id (Decompile.Convert.localName k.val))]
  | .lit b => [.atom (.sym (constKw t)), .atom (.sym (Literal.intSpelling b))]
  | .bin o a b => a.srcToks ++ b.srcToks ++ [.atom (.sym (opKeyword t o))]

end Silmaril.Wasm.Wax.Full.Decompile.Param
