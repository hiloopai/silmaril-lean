module

public import Silmaril.Wasm.Wax.Full.LexInt.Call.Defs

@[expose] public section

/-! # A `run` module body of generated flat call statements, for the lexer lane

A flat generated call `f_j(x_k, x_k', …)` is given by `(j, k, ks)` (`FlatCall`). Its `GenCall` is
`flatCall c`. A non-empty run of call statements `c; c'; …` is printed, inside the `run`
function's braces, as
```
    f_j(x_k, …);
    f_j'(x_k', …);
```
`callLit c cs` is the text between the module prefix `numPrefix w` (which ends with the first
statement's indentation) and the final `;\n}\n`. `callLitKinds c cs` is its token kinds. With no
statements the renderer prints the braces as `{}`: `emptyModuleText w`.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- A flat generated call: callee index `j`, first argument index `k`, further indices `ks`. -/
abbrev FlatCall := Nat × Nat × List Nat

/-- Its generated call `f_j(x_k, x_k', …)`. -/
def flatCall (c : FlatCall) : GenCall := .call c.1 ((c.2.1 :: c.2.2).map .var)

/-- The statements' text after the prefix, before the final `;`. -/
def callLit (c : FlatCall) (cs : List FlatCall) : List Char :=
  (flatCall c).text ++ cs.flatMap fun e => ";\n    ".toList ++ (flatCall e).text

/-- Its token kinds. -/
def callLitKinds (c : FlatCall) (cs : List FlatCall) : List Token :=
  (flatCall c).kinds ++ cs.flatMap fun e => .semi :: (flatCall e).kinds

/-- The `run` module with result type named `w` and an empty body, as the renderer prints it. -/
def emptyModuleText (w : String) : String :=
  "type t_0 = fn() -> " ++ w ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> " ++ w ++ " {}\n"

end Silmaril.Wasm.Wax.Full.LexInt
