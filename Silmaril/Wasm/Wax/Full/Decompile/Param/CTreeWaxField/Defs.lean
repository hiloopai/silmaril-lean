module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs

@[expose] public section

/-! # The fields and declarations `Source.module?` computes for a constant tree

The constant-tree counterparts of `OpTreeWaxContext`'s `waxFields`, `funcDecls` and `passOuts`.
The type field, `typeCtx t` and `passCtx t` are shared with operator trees.
* `ctreeFields t c`: the type field, then the function field with body tokens `c.srcToks`.
* `cfuncDecls t c`: the function `⟨0, [], c.code⟩` and its self-export `"run"`.
* `cpassOuts t c`: the outputs of `field?` on the two fields.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Text.Core Silmaril.Formats.SExpEncoding

/-- The two fields of the identifier-form document of a constant tree. -/
def ctreeFields (t : IntType) (c : CTree t) : List SExp :=
  [waxTypeTree t, listOf (waxFuncHead t ++ c.srcToks)]

/-- The declarations of the function field. -/
def cfuncDecls (t : IntType) (c : CTree t) : List Decl :=
  .func ⟨⟨0⟩, [], c.code⟩ :: selfExports ["run"]

/-- The outputs of `field?` on the two fields. -/
def cpassOuts (t : IntType) (c : CTree t) : List FieldOut :=
  [([.type (funcRec (treeFT t))], typeCtx t, []), (cfuncDecls t c, { funcs := [some "f_0"] }, [])]

end Silmaril.Wasm.Wax.Full.Decompile.Param
