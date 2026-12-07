module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeRead.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # The rendered text of a module of constant-tree functions with direct calls

These model the text production `Render.render` prints for `ktreesAst fs` (#8720):
* `ktypeText t`: the type field of width `t`, `type t_k = fn(T, T) -> T;`, where `t_0` is `i32`
  and `t_1` is `i64`;
* `kfieldText i f name`: function `i`, exported as `name`, of the width of `f`, with body
  `f.2`:
  ```
  #[export = "…"]
  fn f_i: t_k(x_0: T, x_1: T) -> T {
      <KTree.text pStmt f.2>;
  }
  ```
  The export name is printed by production `Render.stringLit` from its UTF-8 bytes, exactly as
  in the `Many*` lane's `fnFieldText`. That printer is total, so every name renders;
* `ktreesText fs`: both type fields, then every function in order.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The rendered type field of width `t`. -/
def ktypeText (t : Silmaril.Wasm.IntType) : String :=
  "type " ++ Convert.typeName (tyNum t) ++ " = fn(" ++ tyName t ++ ", " ++ tyName t ++ ") -> " ++
    tyName t ++ ";\n"

/-- The rendered field of function `i`, exported as `name`. -/
def kfieldText (i : Nat) (f : KFn) (name : String) : String :=
  "#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]\nfn " ++ Convert.funcName i ++
    ": " ++ Convert.typeName (tyNum f.1) ++ "(x_0: " ++ tyName f.1 ++ ", x_1: " ++ tyName f.1 ++
    ") -> " ++ tyName f.1 ++ " {\n    " ++
    String.ofList (f.2.text Render.pStmt) ++ ";\n}\n"

/-- The rendered source of `ktreesAst fs`. -/
def ktreesText (fs : List (String × KFn)) : String :=
  ktypeText .i32 ++ ktypeText .i64 ++
    String.join (fs.zipIdx.map fun (p, i) => kfieldText i p.2 p.1)

end Silmaril.Wasm.Wax.Full.Decompile.Param
