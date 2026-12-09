module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with `br_table`: pinned text, module and canonical form

A Wax switch, `'c: do { 'b: do { 'a: do { br_table ['a, 'b, else 'c] k; } return 10; }
return 20; } 30;`. Alongside it is the text `compileWat {} .plain` prints for it today (executable
evidence in `BrTable/Tests.lean`): flat structure with **named** labels, `br_table $a $b $c`.
`brModule` is the Core module that text reads as (relative depths `br_table 0 1 2`, default `2`);
`canonText`/`canonTree` are its canonical Core WAT. `br_table` has no case in the canonical
sequence parser, so **both** the Wax text and the canonical text are read back by
`parseSupported?`'s `Source.module?` fallback. No parser is changed. The source → text stage is a
named staged hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.BrTable

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def brSrc : String :=
  "type t_0 = fn(i32) -> i32;\n#[export = \"sw\"]\nfn f_0: t_0(k: i32) -> i32 {\n" ++
    "    'c: do { 'b: do { 'a: do { br_table ['a, 'b, else 'c] k; } return 10; } " ++
    "return 20; }\n    30;\n}\n"

/-- The text `compileWat {} .plain` prints for `brSrc` (pinned by executable evidence). -/
def brWat : String :=
  "(type $t_0 (func (param i32) (result i32)))\n" ++
    "(func $f_0 (export \"sw\") (type $t_0) (param $k i32) (result i32)\n" ++
    "  block $c\n    block $b\n      block $a\n        local.get $k\n" ++
    "        br_table $a $b $c\n      end\n      i32.const 10\n      return\n    end\n" ++
    "    i32.const 20\n    return\n  end\n  i32.const 30\n)\n"

/-- A Wax `$name` identifier token. -/
abbrev I (s : String) : Text.SExp := .atom (.id s)

/-- The production lexer's tree for `brWat`: flat structure, named labels. -/
def brTree : Text.SExp :=
  doc [L [K "type", I "t_0", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]],
    L [K "func", I "f_0", L [K "export", .atom (.str [115, 119])], L [K "type", I "t_0"],
      L [K "param", I "k", K "i32"], L [K "result", K "i32"],
      K "block", I "c", K "block", I "b", K "block", I "a", K "local.get", I "k",
      K "br_table", I "a", I "b", I "c", K "end", K "i32.const", K "10", K "return", K "end",
      K "i32.const", K "20", K "return", K "end", K "i32.const", K "30"]]

/-- Relative label depth `n`. -/
abbrev lbl (n : Nat) (h : n < 2 ^ 32 := by decide) : LabelIdx := ⟨⟨n, h⟩⟩

def i32T : Wasm.ValType := .num (.int .i32)

/-- The exact Core module `brWat` reads as. -/
def brModule : Wasm.Module :=
  { types := [⟨[⟨true, [], .func { params := [i32T], results := [i32T] }⟩]⟩],
    funcs := [⟨⟨⟨0, by decide⟩⟩, [],
      [.block .empty
        [.block .empty
          [.block .empty [.localGet ⟨⟨0, by decide⟩⟩, .brTable [lbl 0, lbl 1] (lbl 2)],
           .intConst .i32 10, .return_],
         .intConst .i32 20, .return_],
       .intConst .i32 30]⟩],
    exports := [⟨"sw", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- The canonical Core WAT of `brModule`. -/
def canonText : String :=
  "(module (type (func (param i32) (result i32))) (func (type 0) (local) (block (result) " ++
    "(block (result) (block (result) local.get 0 br_table 0 1 2) i32.const 10 return) " ++
    "i32.const 20 return) i32.const 30) (export \"sw\" (func 0)))"

/-- The innermost canonical block: `(block (result) local.get 0 br_table 0 1 2)`. -/
def canonBlock1 : Text.SExp :=
  L [K "block", L [K "result"], K "local.get", K "0", K "br_table", K "0", K "1", K "2"]

def canonBlock2 : Text.SExp :=
  L [K "block", L [K "result"], canonBlock1, K "i32.const", K "10", K "return"]

def canonBlock3 : Text.SExp :=
  L [K "block", L [K "result"], canonBlock2, K "i32.const", K "20", K "return"]

/-- The canonical function field. -/
def canonFunc : Text.SExp :=
  L [K "func", L [K "type", K "0"], L [K "local"], canonBlock3, K "i32.const", K "30"]

/-- The canonical tree of `brModule`: folded blocks, anonymous indices. -/
def canonTree : Text.SExp :=
  doc [L [K "module",
    L [K "type", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]],
    canonFunc,
    L [K "export", .atom (.str [115, 119]), L [K "func", K "0"]]]]

/-- A one-function module whose body is `(block (result) (block (result) body…))`, for pins of
the fallback's `br_table` parsing. -/
def pinTree (body : List Text.SExp) : Text.SExp :=
  doc [L [K "type", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]],
    L [K "func", L [K "type", K "0"], L [K "local"],
      L [K "block", L [K "result"], L (K "block" :: L [K "result"] :: body)]]]

/-- The module `pinTree` reads as for an inner body `is`. -/
def pinModule (is : List Wasm.Instr) : Wasm.Module :=
  { types := [⟨[⟨true, [], .func { params := [i32T], results := [i32T] }⟩]⟩],
    funcs := [⟨⟨⟨0, by decide⟩⟩, [], [.block .empty [.block .empty is]]⟩] }

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `brWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatBrTable : Prop :=
  Pipeline.compileWat {} .plain brSrc.toUTF8 = .ok brWat

end Silmaril.Wasm.Wax.Full.CoreWat.BrTable
