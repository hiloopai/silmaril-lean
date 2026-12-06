module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with tables and indirect calls: pinned text, module, canonical form

A Wax source with a typed table `t: &?ft [4]`, an untyped table `u: &?func [4]`, a passive element
segment `elem e: &ft = [id]`, and three exported functions: `t[i](7)` (`call_indirect`),
`(u[i] as &ft)(7)` (`call_indirect` through the untyped table) and `become t[i](7)`
(`return_call_indirect`). Alongside it is the text `compileWat {} .plain` prints for it today
(executable evidence in `CallIndirect/Tests.lean`). Wax prints named, inline-typed functions and
`call_indirect $t (type $ft)`. `ciModule` is the Core module that text reads as;
`canonText`/`canonTree` are its canonical Core WAT, where the table index is printed even when it
is `0`. The canonical parser has no `table`, `elem`, `call_indirect` or `return_call_indirect`
case, so **both** the Wax text and the canonical text are read back by `parseSupported?`'s
`Source.module?` fallback. No parser is changed. The source → text stage is a named staged
hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def ciSrc : String :=
  "type ft = fn(x: i32) -> i32;\ntable t: &?ft [4];\ntable u: &?func [4];\n" ++
    "fn id: ft(x: i32) -> i32 { x; }\nelem e: &ft = [id];\n" ++
    "#[export = \"ind\"]\nfn indirect(i: i32) -> i32 { t[i](7); }\n" ++
    "#[export = \"ind2\"]\nfn indirect2(i: i32) -> i32 { (u[i] as &ft)(7); }\n" ++
    "#[export = \"tail\"]\nfn tailind(i: i32) -> i32 { become t[i](7); }\n"

/-- The text `compileWat {} .plain` prints for `ciSrc` (pinned by executable evidence). -/
def ciWat : String :=
  "(type $ft (func (param $x i32) (result i32)))\n(table $t 4 (ref null $ft))\n" ++
    "(table $u 4 funcref)\n(func $id (type $ft) (param $x i32) (result i32)\n" ++
    "  local.get $x\n)\n(elem $e (ref $ft) (item ref.func $id))\n" ++
    "(func $indirect (export \"ind\") (param $i i32) (result i32)\n  i32.const 7\n" ++
    "  local.get $i\n  call_indirect $t (type $ft)\n)\n" ++
    "(func $indirect2 (export \"ind2\") (param $i i32) (result i32)\n  i32.const 7\n" ++
    "  local.get $i\n  call_indirect $u (type $ft)\n)\n" ++
    "(func $tailind (export \"tail\") (param $i i32) (result i32)\n  i32.const 7\n" ++
    "  local.get $i\n  return_call_indirect $t (type $ft)\n)\n"

/-- A Wax `$name` identifier token. -/
abbrev I (s : String) : Text.SExp := .atom (.id s)

/-- A Wax function `(func $f (export "n") (param $i i32) (result i32) i32.const 7 local.get $i
op $tab (type $ft))`. -/
def waxIndirect (f : String) (name : List UInt8) (op tab : String) : Text.SExp :=
  L [K "func", I f, L [K "export", .atom (.str name)], L [K "param", I "i", K "i32"],
    L [K "result", K "i32"], K "i32.const", K "7", K "local.get", I "i", K op, I tab,
    L [K "type", I "ft"]]

/-- The production lexer's tree for `ciWat`. -/
def ciTree : Text.SExp :=
  doc [L [K "type", I "ft", L [K "func", L [K "param", I "x", K "i32"], L [K "result", K "i32"]]],
    L [K "table", I "t", K "4", L [K "ref", K "null", I "ft"]],
    L [K "table", I "u", K "4", K "funcref"],
    L [K "func", I "id", L [K "type", I "ft"], L [K "param", I "x", K "i32"],
      L [K "result", K "i32"], K "local.get", I "x"],
    L [K "elem", I "e", L [K "ref", I "ft"], L [K "item", K "ref.func", I "id"]],
    waxIndirect "indirect" [105, 110, 100] "call_indirect" "t",
    waxIndirect "indirect2" [105, 110, 100, 50] "call_indirect" "u",
    waxIndirect "tailind" [116, 97, 105, 108] "return_call_indirect" "t"]

def i32T : Wasm.ValType := .num (.int .i32)

/-- Type index 0, the declared `(i32) → i32` function type. -/
abbrev ty0 : TypeIdx := ⟨⟨0, by decide⟩⟩

/-- An indirect-call body `i32.const 7 local.get 0 c`. -/
def indirectBody (c : Wasm.Instr) : List Wasm.Instr :=
  [.intConst .i32 7, .localGet ⟨⟨0, by decide⟩⟩, c]

/-- The exact Core module `ciWat` reads as. -/
def ciModule : Wasm.Module :=
  { types := [⟨[⟨true, [], .func { params := [i32T], results := [i32T] }⟩]⟩],
    tables :=
      [⟨⟨.i32, ⟨4, none⟩, ⟨true, .typeIdx ty0⟩⟩, [.refNull (.typeIdx ty0)]⟩,
       ⟨⟨.i32, ⟨4, none⟩, ⟨true, .abstract .func⟩⟩, [.refNull (.abstract .func)]⟩],
    funcs :=
      [⟨ty0, [], [.localGet ⟨⟨0, by decide⟩⟩]⟩,
       ⟨ty0, [], indirectBody (.callIndirect ⟨⟨0, by decide⟩⟩ ty0)⟩,
       ⟨ty0, [], indirectBody (.callIndirect ⟨⟨1, by decide⟩⟩ ty0)⟩,
       ⟨ty0, [], indirectBody (.returnCallIndirect ⟨⟨0, by decide⟩⟩ ty0)⟩],
    elems := [⟨⟨false, .typeIdx ty0⟩, [[.refFunc ⟨⟨0, by decide⟩⟩]], .passive⟩],
    exports := [⟨"ind", .func ⟨⟨1, by decide⟩⟩⟩, ⟨"ind2", .func ⟨⟨2, by decide⟩⟩⟩,
      ⟨"tail", .func ⟨⟨3, by decide⟩⟩⟩] }

/-- The canonical text of `ciModule`. -/
def canonText : String :=
  "(module (type (func (param i32) (result i32))) (table 4 (ref null 0)) " ++
    "(table 4 (ref null func)) (func (type 0) (local) local.get 0) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 call_indirect 0 (type 0)) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 call_indirect 1 (type 0)) " ++
    "(func (type 0) (local) i32.const 7 local.get 0 return_call_indirect 0 (type 0)) " ++
    "(elem (ref 0) (item ref.func 0)) (export \"ind\" (func 1)) (export \"ind2\" (func 2)) " ++
    "(export \"tail\" (func 3)))"

/-- A canonical indirect-call function field. -/
def canonIndirect (op tab : String) : Text.SExp :=
  L [K "func", L [K "type", K "0"], L [K "local"], K "i32.const", K "7", K "local.get", K "0",
    K op, K tab, L [K "type", K "0"]]

/-- The first canonical table field: `(table 4 (ref null 0))`. -/
def canonTable1 : Text.SExp := L [K "table", K "4", L [K "ref", K "null", K "0"]]

/-- The canonical fields after the first table. -/
def canonRest : List Text.SExp :=
  [L [K "table", K "4", L [K "ref", K "null", K "func"]],
    L [K "func", L [K "type", K "0"], L [K "local"], K "local.get", K "0"],
    canonIndirect "call_indirect" "0", canonIndirect "call_indirect" "1",
    canonIndirect "return_call_indirect" "0",
    L [K "elem", L [K "ref", K "0"], L [K "item", K "ref.func", K "0"]],
    L [K "export", .atom (.str [105, 110, 100]), L [K "func", K "1"]],
    L [K "export", .atom (.str [105, 110, 100, 50]), L [K "func", K "2"]],
    L [K "export", .atom (.str [116, 97, 105, 108]), L [K "func", K "3"]]]

/-- The canonical type field. -/
def canonType : Text.SExp :=
  L [K "type", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]]

/-- The canonical tree of `ciModule`. -/
def canonTree : Text.SExp :=
  doc [L (K "module" :: canonType :: canonTable1 :: canonRest)]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `ciWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatCallIndirect : Prop :=
  Pipeline.compileWat {} .plain ciSrc.toUTF8 = .ok ciWat

end Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect
