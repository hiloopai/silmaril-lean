module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with `become` (direct tail calls): pinned text

A Wax source with one type `t_0 = fn(i32) -> i32` and two exported functions, `even` and `odd`,
each of which returns a constant when `n <=s 0` and otherwise tail-calls the other on `n - 1`
with `become`. Alongside it is the text `compileWat {} .plain` prints for it today (executable
evidence in `ReturnCall/Tests.lean`). Wax names the type, the callees and the parameter
(`return_call $f_1`, `local.get $n`); the Core module it reads as uses anonymous indices. The
source → text stage is a named staged hypothesis, as for `CoreWat.Call`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def returnCallSrc : String :=
  "type t_0 = fn(i32) -> i32;\n" ++
    "#[export = \"even\"]\nfn f_0: t_0(n: i32) -> i32 {\n    if n <=s 0 => i32 {\n" ++
    "        1;\n    } else {\n        become f_1(n - 1);\n    }\n}\n" ++
    "#[export = \"odd\"]\nfn f_1: t_0(n: i32) -> i32 {\n    if n <=s 0 => i32 {\n" ++
    "        0;\n    } else {\n        become f_0(n - 1);\n    }\n}\n"

/-- One function of the text: export `name`, base constant `base`, tail callee `callee`. -/
def funcWat (self name base callee : String) : String :=
  "(func $" ++ self ++ " (export \"" ++ name ++ "\") (type $t_0) (param $n i32) (result i32)\n" ++
    "  local.get $n\n  i32.const 0\n  i32.le_s\n  if (result i32)\n    i32.const " ++ base ++
    "\n  else\n    local.get $n\n    i32.const 1\n    i32.sub\n    return_call $" ++ callee ++
    "\n  end\n)\n"

/-- The text `compileWat {} .plain` prints for `returnCallSrc` (pinned by executable evidence). -/
def returnCallWat : String :=
  "(type $t_0 (func (param i32) (result i32)))\n" ++ funcWat "f_0" "even" "1" "f_1" ++
    funcWat "f_1" "odd" "0" "f_0"

/-- A Wax `$name` identifier token. -/
abbrev I (s : String) : Text.SExp := .atom (.id s)

/-- The production lexer's tree for one function of `returnCallWat`. -/
def funcTree (self : String) (name : List UInt8) (base callee : String) : Text.SExp :=
  L [K "func", I self, L [K "export", .atom (.str name)], L [K "type", I "t_0"],
    L [K "param", I "n", K "i32"], L [K "result", K "i32"],
    K "local.get", I "n", K "i32.const", K "0", K "i32.le_s", K "if", L [K "result", K "i32"],
    K "i32.const", K base, K "else", K "local.get", I "n", K "i32.const", K "1", K "i32.sub",
    K "return_call", I callee, K "end"]

/-- The production lexer's tree for `returnCallWat`. -/
def returnCallTree : Text.SExp :=
  doc [L [K "type", I "t_0", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]],
    funcTree "f_0" [101, 118, 101, 110] "1" "f_1", funcTree "f_1" [111, 100, 100] "0" "f_0"]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `returnCallWat`. Not
kernel-reduced here: executable evidence only (`ReturnCall/Tests.lean`). -/
def Task.compileWatReturnCall : Prop :=
  Pipeline.compileWat {} .plain returnCallSrc.toUTF8 = .ok returnCallWat

end Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall
