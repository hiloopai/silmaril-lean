module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs

@[expose] public section

/-! # Rendered text of the arbitrary-length constant profile

`fnFieldText i lit name` is the rendered field of function `i`:
```
#[export = <Render.stringLit name>]
fn f_i: t_0() -> i32 {
    <lit>;
}
```
The export name appears exactly as the production string-literal printer writes it
(`Render.stringLit` of its UTF-8 bytes). That printer writes printable ASCII other than `"` and
`\` as is, and every other byte as `\xNN`. `manyConstText fs` is the whole module: the type line,
then each function's field in order. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The rendered field of function `i` with literal text `lit` and export name `name`. -/
def fnFieldText (i : Nat) (lit name : String) : String :=
  "#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]\nfn " ++ Convert.funcName i ++
    ": t_0() -> i32 {\n    " ++ lit ++ ";\n}\n"

/-- The rendered source of `manyConstAst fs`. -/
def manyConstText (fs : List (String × BitVec 32)) : String :=
  "type t_0 = fn() -> i32;\n" ++
    String.join (fs.zipIdx.map fun (p, i) => fnFieldText i (Literal.intSpelling p.2) p.1)

end Silmaril.Wasm.Wax.Full.Decompile.Param
