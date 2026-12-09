module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # End-to-end tests of the full pipeline

Wax source text in, WebAssembly binary out, compared byte for byte with the reference
compiler (`wax` v0.3.0, release `wax-linux-x86_64`, `wax p.wax -o p.wasm`). The `name`
section is included in the comparison.
-/

namespace Silmaril.Wasm.Wax.Full.Pipeline.Tests

meta section

def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let d := "0123456789abcdef".toList
    String.ofList [d[x.toNat / 16]!, d[x.toNat % 16]!])

def run (src : String) : String :=
  match compile {} src.toUTF8 with
  | .ok b => hex b
  | .error e => "error: " ++ e.message

-- `#[export = "add"] fn add(x: i32, y: i32) -> i32 { x + y; }`
#guard run "#[export = \"add\"]\nfn add(x: i32, y: i32) -> i32 { x + y; }\n" ==
  "0061736d0100000001070160027f7f017f030201000707010361646400000a09010700200020016a0b0018046e616d6501060100036164640209010002000178010179"

/-! ### Signed Int32 hex spellings in packed data

WAX v0.3.0 keeps the spelling in both text modes. In the binary, the passive
segments start with `80`, `00 80`, `00 80` and `ff`, respectively. -/

def packedHex : String :=
  "data a = [i8: 0xffff_ff80, 0xffffffff, 255];\n" ++
  "data b = [i16: 0xffff8000, 0xffffff01, 65535];\n" ++
  "data c = [v128: i16x8(0xffff8000, 1, 2, 3, 4, 5, 6, 7)];\n" ++
  "data d = [v128: i8x16(0xffffffff, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)];\n"

def packedHexWat : String :=
  "(data $a (i8 0xffff_ff80 0xffffffff 255))\n" ++
  "(data $b (i16 0xffff8000 0xffffff01 65535))\n" ++
  "(data $c (v128 i16x8 0xffff8000 1 2 3 4 5 6 7))\n" ++
  "(data $d (v128 i8x16 0xffffffff 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))\n"

#guard (parseString packedHex).toOption.isSome
#guard (compileWat {} .wax packedHex.toUTF8).toOption == some packedHexWat
#guard (compileWat {} .plain packedHex.toUTF8).toOption == some packedHexWat
#guard run packedHex ==
  "0061736d010000000c01040b3204010380ffff0106008001ffffff0110008001000200030004000500060007000110ff0102030405060708090a0b0c0d0e0f0014046e616d65090d04000161010162020163030164"

-- Instruction lanes do not have the Int32 spelling rule of data lanes.
#guard (compile {} "fn f() -> v128 { v128::i16x8(0xffff8000, 1, 2, 3, 4, 5, 6, 7); }".toUTF8).toOption.isNone

-- Not arbitrary truncation, nor unsigned decimal reinterpretation.
#guard ["i8: 0xffffff7f", "i16: 0xffff7fff", "i8: 0x100", "i8: 4294967295"].all fun item =>
  (compile {} ("data a = [" ++ item ++ "];\n").toUTF8).toOption.isNone

/-! ### Unresolved conditionals

Each case was compared with `wax` v0.3.0: `-f wasm`, `-f wat --unfold` (the layout
`Wat.Mode.wax` prints) and `-f wat --desugar`. -/

def sizeSrc : String :=
  "#[if(debug)]\n{\n    #[export = \"size\"]\n    fn size() -> i32 { 16; }\n}\n#[else]\n{\n" ++
  "    #[export = \"size\"]\n    fn size() -> i32 { 20; }\n}\nfn other() -> i32 { 1; }\n"

-- Binary output is refused (`Conditional_in_binary`, `conditional/unresolved-binary`).
#guard match compile {} sizeSrc.toUTF8 with
  | .error (.resolve m) => m == "Conditional annotations cannot be emitted to the WebAssembly binary format."
  | _ => false
-- Wax WAT keeps them as `(@if …)`, byte for byte as the reference prints them.
#guard (compileWat {} .wax sizeSrc.toUTF8).toOption == some
  ("(@if $debug\n  (@then (func $size (export \"size\") (result i32) i32.const 16))\n" ++
   "  (@else (func $size (export \"size\") (result i32) i32.const 20))\n)\n" ++
   "(func $other (result i32)\n  i32.const 1\n)\n")
-- Plain WAT (`--desugar`) refuses them.
#guard match compileWat {} .plain sizeSrc.toUTF8 with
  | .error (.resolve m) => m == "A conditional annotation cannot be desugared to plain WebAssembly text."
  | _ => false
-- A guarded export is a conditional too: `(@if (not $bootstrap) …)`.
#guard match compileWat {} .wax
    "#[export]\n#[export = \"add_alias\", if(not(bootstrap))]\nfn add(x: i32, y: i32) -> i32 { x + y; }\n".toUTF8 with
  | .ok w => (w.splitOn "(@if (not $bootstrap)").length == 2
  | .error _ => false
-- Every configuration is type-checked: an error in one branch rejects the module, in
-- WAT and in binary (`wax` reports it "reachable when debug").
def badBranch : String := "#[if(debug)]\n{\n    fn helper() -> i32 { 1.5; }\n}\n"
#guard match compileWat {} .wax badBranch.toUTF8 with
  | .error (.typing _) => true
  | _ => false
#guard match compile {} badBranch.toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- A name defined under `debug` is unbound in the configuration without it
-- (`conditional/unbound-guarded`, without its `-D`).
#guard match compileWat {} .wax
    "#[if(debug)]\n{\n    fn g() -> i32 { 1; }\n}\n#[export = \"h\"]\nfn h() -> i32 { g(); }\n".toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- Diagnostic precedence, as upstream: a configuration's type error comes before the
-- refusals, in plain WAT and binary alike.
#guard match compileWat {} .plain badBranch.toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- `-D` resolving some variables but not all: `any(a, b)` with `-D a=false` leaves `b`,
-- and `g` is unbound when not `b` (rejected); with `-D a=true` the guard is resolved.
def orSrc : String :=
  "#[if(any(a, b))]\n{ fn g() -> i32 { 1; } }\n#[export = \"h\"]\nfn h() -> i32 { g(); }\n"
#guard match compileWat { defines := [("a", .bool false)] } .wax orSrc.toUTF8 with
  | .error (.typing _) => true
  | _ => false
#guard (compileWat { defines := [("a", .bool true)] } .wax orSrc.toUTF8).toOption.isSome
-- Nested guards with `-D b=false`: the outer `#[if(a)]` survives with an empty branch, so
-- plain WAT still refuses it.
def nestedSrc : String := "#[if(a)]\n{\n    #[if(b)]\n    { fn f() -> i32 { 1.5; } }\n}\n"
#guard match compileWat { defines := [("b", .bool false)] } .plain nestedSrc.toUTF8 with
  | .error (.resolve _) => true
  | _ => false
-- Contradictory guards (`#[if(a)] { #[if(not(a))] { … } }`) make a branch unreachable:
-- upstream accepts the module and prints the branch as written. Here every configuration
-- type-checks but the combined lowering fails, which is reported as unsupported ("combined
-- conditional lowering failed after each configuration type-checked"), never as a
-- rejection: the failure alone does not show the branch is unreachable. Plain WAT and
-- binary still refuse the module, as upstream does.
def unreachSrc : String := "#[if(a)]\n{\n    #[if(not(a))]\n    { fn f() -> i32 { 1.5; } }\n}\n"
#guard match compileWat {} .wax unreachSrc.toUTF8 with
  | .error (.unsupported "module" m) =>
    m.startsWith "combined conditional lowering failed after each configuration type-checked"
  | _ => false
#guard match compileWat {} .plain unreachSrc.toUTF8 with
  | .error (.resolve _) => true
  | _ => false
#guard match compile {} unreachSrc.toUTF8 with
  | .error (.resolve _) => true
  | _ => false
-- Statement-level `#[if]` (#8064's `Instr.ifAnnotation`): printed as `(@if …)` inside
-- the body, as the reference prints it; refused by plain WAT and binary.
def stmtSrc : String :=
  "import \"env\" { fn log(x: i32); }\n#[export = \"f\"]\nfn f(x: i32) -> i32 {\n" ++
  "    #[if(debug)]\n    { log(x); }\n    x;\n}\n"
#guard (compileWat {} .wax stmtSrc.toUTF8).toOption == some
  ("(import \"env\" \"log\" (func $log (param $x i32)))\n" ++
   "(func $f (export \"f\") (param $x i32) (result i32)\n" ++
   "  (@if $debug (@then local.get $x call $log))\n  local.get $x\n)\n")
#guard match compileWat {} .plain stmtSrc.toUTF8 with
  | .error (.resolve m) => m == "A conditional annotation cannot be desugared to plain WebAssembly text."
  | _ => false
#guard match compile {} stmtSrc.toUTF8 with
  | .error (.resolve m) => m == "Conditional annotations cannot be emitted to the WebAssembly binary format."
  | _ => false
-- With `-D debug` the guard is inlined: no `(@if …)` remains.
#guard match compileWat { defines := [("debug", .bool true)] } .wax stmtSrc.toUTF8 with
  | .ok w => (w.splitOn "(@if").length == 1 && (w.splitOn "call $log").length == 2
  | .error _ => false
-- Nested statement guards, and branches that both return.
#guard match compileWat {} .wax
    ("import \"env\" { fn log(x: i32); }\nfn f(x: i32) -> i32 {\n    #[if(a)]\n    {\n" ++
     "        #[if(b)]\n        { log(1); }\n        #[else]\n        { log(2); }\n    }\n    x;\n}\n").toUTF8 with
  | .ok w => (w.splitOn "(@if $a\n    (@then\n      (@if $b (@then i32.const 1 call $log) (@else i32.const 2 call $log))))").length == 2
  | .error _ => false
#guard (compileWat {} .wax
    "fn f() -> i32 {\n    #[if(debug)]\n    { return 1; }\n    #[else]\n    { return 2; }\n}\n".toUTF8).toOption.isSome
-- Branches that leave a value: the statement's value (`(@if $a (@then local.get $x)
-- (@else i32.const 2))`, as the reference prints it).
#guard (compileWat {} .wax "fn f(x: i32) -> i32 {\n    #[if(a)]\n    { x; }\n    #[else]\n    { 2; }\n}\n".toUTF8).toOption ==
  some "(func $f (param $x i32) (result i32)\n  (@if $a (@then local.get $x) (@else i32.const 2))\n)\n"
-- What a branch starts from. The stack: a live value before the guard is a branch's `_`
-- (upstream inlines the chosen branch), and without `#[else]` it passes through.
#guard (compileWat {} .wax "fn f(x: i32) -> i32 {\n    x;\n    #[if(a)] { _ + 1; }\n}\n".toUTF8).toOption ==
  some "(func $f (param $x i32) (result i32)\n  local.get $x\n  (@if $a (@then i32.const 1 i32.add))\n)\n"
#guard (compileWat {} .wax
    "fn f(x: i32) -> i32 {\n    x;\n    #[if(a)] { _ + 1; } #[else] { _ * 2; }\n}\n".toUTF8).toOption.isSome
-- Definite initialization: a local initialized in both branches is initialized after
-- the guard; initialized in one branch only, reading it is a rejection (as upstream, in
-- every mode).
def initSrc (els : String) : String :=
  "type t = { v: i32 };\nfn f() -> i32 {\n    let r: &t;\n    #[if(a)] { r = {t| v: 1}; }" ++ els ++ "\n    r.v;\n}\n"
#guard (compileWat {} .wax (initSrc " #[else] { r = {t| v: 2}; }").toUTF8).toOption.isSome
#guard [compileWat {} .wax (initSrc "").toUTF8, compileWat {} .plain (initSrc "").toUTF8].all fun
  | .error (.typing m) => (m.splitOn "The local variable 'r' has not been initialized.").length == 2
  | _ => false
#guard match compile {} (initSrc "").toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- An initialization join through an outer open guard: the inner `#[if(b)]` join feeds
-- the outer `#[if(a)]` join (each branch's own end state, never a nested sequence's).
-- With both inner branches assigning, `r` is initialized after the outer guard;
-- with the inner then-branch only, it is not, unless `-D b` keeps that branch (partial
-- `-D`, outer guard still open). Verdicts and WAT as `wax` v0.3.0.
def nestedInit (innerElse : String) : String :=
  "type t = { v: i32 };\nfn f() -> i32 {\n    let r: &t;\n    #[if(a)] {\n" ++
  "        #[if(b)] { r = {t| v: 1}; }" ++ innerElse ++ "\n    } #[else] {\n" ++
  "        r = {t| v: 3};\n    }\n    r.v;\n}\n"
#guard (compileWat {} .wax (nestedInit " #[else] { r = {t| v: 2}; }").toUTF8).toOption.isSome
#guard match compileWat {} .wax (nestedInit "").toUTF8 with
  | .error (.typing m) => (m.splitOn "has not been initialized").length == 2
  | _ => false
#guard (compileWat { defines := [("b", .bool true)] } .wax (nestedInit "").toUTF8).toOption.isSome
#guard match compileWat { defines := [("b", .bool false)] } .wax (nestedInit "").toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- A `do` block's initialization ends with the block (Wasm local initialization), also
-- inside a guard branch: rejected unless `-D a=false` selects the other branch.
def blockInit : String :=
  "type t = { v: i32 };\nfn f() -> i32 {\n    let r: &t;\n    #[if(a)] {\n" ++
  "        do { r = {t| v: 1}; }\n    } #[else] {\n        r = {t| v: 3};\n    }\n    r.v;\n}\n"
#guard match compileWat {} .wax blockInit.toUTF8 with
  | .error (.typing _) => true
  | _ => false
#guard (compile { defines := [("a", .bool false)] } blockInit.toUTF8).toOption.isSome

-- A configuration's type error, and a `let` inside a surviving branch, are rejections
-- in every mode (upstream's `let_in_conditional`).
#guard match compileWat {} .wax
    "fn f() -> i32 {\n    #[if(debug)]\n    { return 1; }\n    #[else]\n    { return 1.5; }\n}\n".toUTF8 with
  | .error (.typing _) => true
  | _ => false
def letSrc : String := "fn f() -> i32 {\n    #[if(debug)]\n    { let s: i32 = 16; }\n    return 0;\n}\n"
#guard [compileWat {} .wax letSrc.toUTF8, compileWat {} .plain letSrc.toUTF8].all fun
  | .error (.typing m) => m.startsWith "A let binding is not allowed inside a conditional annotation"
  | _ => false
#guard match compile {} letSrc.toUTF8 with
  | .error (.typing _) => true
  | _ => false

/-! ### Value conditions (`Conditions`), compared with `wax` v0.3.0 -/

def strSrc : String :=
  "#[if(target = \"wasi\")] { fn f() -> i32 { 1; } }\n#[if(target = \"web\")] { fn f() -> i32 { 2; } }\n"
-- String equality partitions `target` into `"wasi"`, `"web"` and neither.
#guard (compileWat {} .wax strSrc.toUTF8).toOption.map (·.startsWith "(@if (= $target \"wasi\")") == some true
-- Typing every configuration: `f` is unbound when `target` is neither (rejected), and a
-- branch's type error under `target != "wasi"` is found.
#guard match compileWat {} .wax (strSrc ++ "#[export = \"g\"]\nfn g() -> i32 { f(); }\n").toUTF8 with
  | .error (.typing _) => true
  | _ => false
#guard match compileWat {} .wax
    "#[if(target = \"wasi\")] { fn f() -> i32 { 1; } }\n#[if(target != \"wasi\")] { fn f() -> i32 { 1.5; } }\n".toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- Versions in the dense order of their constants: `=`/`!=` cover every case, so `f` is
-- always bound; a gap with no integer inside, and the region below `(0, 0, 0)`, are
-- configurations upstream explores, so their type errors reject.
#guard (compileWat {} .wax ("#[if(v = (2, 0, 0))] { fn f() -> i32 { 1; } }\n" ++
  "#[if(v != (2, 0, 0))] { fn f() -> i32 { 2; } }\n#[export = \"f\"]\nfn g() -> i32 { f(); }\n").toUTF8).toOption.isSome
#guard [ "#[if(all(v > (1, 0, 0), v < (1, 0, 1)))] { fn f() -> i32 { 1.5; } }\n",
         "#[if(v < (0, 0, 0))] { fn f() -> i32 { 1.5; } }\n",
         "#[if(all(debug, target = \"wasi\", v >= (2, 0, 0)))] { fn f() -> i32 { 1.5; } }\n" ].all fun src =>
  match compileWat {} .wax src.toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- Ill-formed conditions are upstream's errors.
#guard compileWat {} .wax "#[if(target = \"wasi\")] { fn f() {} }\n#[if(target)] { fn g() {} }\n".toUTF8 |>.toOption.isNone
#guard match compileWat {} .wax "#[if(target = \"wasi\")] { fn f() {} }\n#[if(target)] { fn g() {} }\n".toUTF8 with
  | .error (.typing m) => m == "Variable $target is used with inconsistent types."
  | _ => false
#guard match compileWat {} .wax "#[if(target < \"wasi\")] { fn f() {} }\n".toUTF8 with
  | .error (.typing m) => m == "Strings can only be compared with = or <> in a condition."
  | _ => false
-- Partial `-D`: resolving `debug` or `target` leaves the rest open.
def partialSrc : String :=
  "#[if(all(debug, target = \"wasi\"))] { fn f() -> i32 { 1.5; } }\n#[if(any(not(debug), v >= (1, 2, 3)))] { fn g() -> i32 { 1; } }\n"
#guard [compileWat {} .wax partialSrc.toUTF8,
        compileWat { defines := [("debug", .bool true)] } .wax partialSrc.toUTF8,
        compileWat { defines := [("target", .string "wasi".toUTF8.toList)] } .wax partialSrc.toUTF8].all fun
  | .error (.typing _) => true
  | _ => false
#guard (compileWat { defines := [("debug", .bool false)] } .wax partialSrc.toUTF8).toOption.isSome
#guard (compileWat { defines := [("target", .string "web".toUTF8.toList)] } .wax partialSrc.toUTF8).toOption.isSome
-- More than 8 variables are explored: 10 independent guards (1024 configurations), the
-- last one ill-typed, reject as upstream.
def manySrc (n : Nat) (bad : Bool) : String :=
  String.join ((List.range n).map fun i =>
    if bad && i + 1 == n then s!"#[if(a{i})] \{ fn f{i}() -> i32 \{ 1.5; } }\n"
    else s!"#[if(a{i})] \{ fn f{i}() \{} }\n")
#guard match compileWat {} .wax (manySrc 10 true).toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- 13 independent guards have 8192 distinct guard outcomes: upstream truncates its run
-- exploration at 4096 and warns; here it is a resource exit, unsupported.
#guard match compileWat {} .wax (manySrc 13 false).toUTF8 with
  | .error (.unsupported "module" m) => (m.splitOn "more than 4096 distinct guard outcomes").length == 2
  | _ => false
-- One conjunction of 13 variables: 8192 region combinations but two guard outcomes, so
-- it is explored, as upstream explores its two runs (WAT and type error as `wax`).
def conjSrc (n : Nat) (body : String) : String :=
  s!"#[if(all({", ".intercalate ((List.range n).map (s!"a{·}"))}))] \{ fn f() -> i32 \{ {body} } }\n"
#guard (compileWat {} .wax (conjSrc 13 "1;").toUTF8).toOption.map (·.startsWith "(@if (and $a0 $a1") == some true
#guard match compileWat {} .wax (conjSrc 13 "1.5;").toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- 19 variables are 524288 region combinations, past the enumeration budget: a resource
-- exit here, though upstream (two runs) accepts.
#guard match compileWat {} .wax (conjSrc 19 "1;").toUTF8 with
  | .error (.unsupported "module" m) => (m.splitOn "exceed the enumeration budget").length == 2
  | _ => false
-- One traversal: every condition `collect` finds is one `apply` rewrites, attribute
-- guards and statement guards included.
#guard (Conditions.collect (match frontEndString {} ("#[export]\n#[export = \"x\", if(b)]\n" ++
    "fn f() { #[if(c)] { nop; } }\n#[if(a)] { const g: i32 = 1; }\n") with | .ok m => m | .error _ => [])).length == 3
-- What `apply` produces, not only how many conditions `collect` finds. A module mixing an
-- attribute guard, statement guards (nested in a branch's function too) and field
-- conditionals (nested, with an `#[else]`), in all eight configurations of `a`, `b` and `c`:
-- 1. `apply` rewrites exactly the collected conditions, in order, each to its value;
-- 2. specializing the rewritten module gives the module the front end gives with those
--    values as `-D`, an independent evaluation (`Preprocess.specialize`);
-- 3. complementary configurations give different modules (every choice is visible).
def travSrc : String :=
  "#[export = \"x\", if(b)]\nfn f() { #[if(c)] { nop; } #[else] { unreachable; } }\n" ++
  "#[if(a)] { const g: i32 = 1; #[if(not(c))] { fn h() { #[if(b)] { nop; } } } }\n" ++
  "#[else] { const g: i64 = 2; }\n"
def travM : Module Loc := match frontEndString {} travSrc with | .ok m => m | .error _ => []
def travVars : Conditions.Vars :=
  match (Conditions.collect travM).foldlM Conditions.scan [] with | .ok v => v | .error _ => []
def travCfg (a b c : Bool) : Conditions.Config :=
  [("a", .bool a), ("b", .bool b), ("c", .bool c)]
def travDefs (a b c : Bool) : Options := { defines := [("a", .bool a), ("b", .bool b), ("c", .bool c)] }
def travApplied (a b c : Bool) : Option (Module Loc) :=
  (specialize [("<configuration>", .bool true)] (Conditions.apply travVars (travCfg a b c) travM)).toOption
#guard (Conditions.collect travM).length == 5 && travVars.map (·.1) == ["c", "b", "a"]
#guard [false, true].all fun a => [false, true].all fun b => [false, true].all fun c =>
  let ρ := travCfg a b c
  Conditions.collect (Conditions.apply travVars ρ travM) ==
    (Conditions.collect travM).map (Conditions.constCond ∘ Conditions.eval travVars ρ) &&
  travApplied a b c == (frontEndString (travDefs a b c) travSrc).toOption &&
  travApplied a b c != travApplied (!a) (!b) (!c)
-- Spot checks of the specialized result: the export only under `b`; `h` only under
-- `a ∧ ¬c`; `g`'s type follows `a`.
#guard (compileWat (travDefs true true false) .plain travSrc.toUTF8).toOption ==
  some ("(func $f (export \"x\")\n  unreachable\n)\n(global $g i32\n  i32.const 1\n)\n" ++
    "(func $h\n  nop\n)\n")
#guard (compileWat (travDefs false false true) .plain travSrc.toUTF8).toOption ==
  some "(func $f\n  nop\n)\n(global $g i64\n  i64.const 2\n)\n"

-- A value condition alone is explored like a boolean one.
#guard (compileWat {} .wax "#[if(target = \"wasi\")]\n{ fn f() {} }\n".toUTF8).toOption.isSome
-- Names declared differently per branch (`conditional/alias-narrow` without its `-D`):
-- each branch keeps its own, and the shared code, lowered once, is validated in every
-- configuration, as upstream validates its stitched output.
#guard (compileWat {} .wax
    "#[if(p)]\n{ type word = i64; }\n#[else]\n{ type word = i32; }\nfn f(n: word) -> word { n; }\n".toUTF8).toOption.isSome
def hSrc (t1 t2 : String) (use : String) : String :=
  s!"#[if(p)]\n\{ fn h() -> {t1} \{ 1; } }\n#[else]\n\{ fn h() -> {t2} \{ 1; } }\n#[export = \"f\"]\nfn f() -> i32 \{ {use} }\n"
-- Same signature: accepted.
#guard (compileWat {} .wax (hSrc "i32" "i32" "h();").toUTF8).toOption.isSome
-- The exact report of an invalid combined output after every configuration type-checked
-- on its own: never decisive, in any mode (`reportedBeforeRefusal`). The reason differs
-- with the owner plan: with it, selection follows upstream's owner runs and what is not
-- shown is equality with upstream's stitched output; without it, owner-run selection
-- itself is missing.
def undecidedStitch (detail : String) (planned : Bool := true) : String :=
  "the combined output is invalid in a configuration (in a configuration of the conditionals: " ++
  detail ++ ") after each configuration type-checked on its own, " ++
  (if planned then "with upstream's owner plan; only configurations typed on their own reject, " ++
      "so this is not decided"
   else "owner-run selection is not implemented, so this is not decided") ++ " (module lane)"
def undecided {α : Type} (detail : String) (r : Except Error α) (planned : Bool := true) : Bool :=
  match r with
  | .error (.unsupported "module" m) => m == undecidedStitch detail planned
  | _ => false
-- Different signatures, used outside the branches: each configuration type-checks on its
-- own, and upstream rejects ("Type mismatch …, reachable when not $p"). That rejection
-- comes from upstream's stitched output; ours is not known to be the same stitching, so
-- the module is unsupported in every mode, a differential gap
-- (`tests/wax-full/text/cond/owner/fn_sig.wax`).
#guard undecided "function 1: type mismatch" (compileWat {} .wax (hSrc "i64" "i32" "let x = h(); 0;").toUTF8) &&
  undecided "function 1: type mismatch" (compileWat {} .plain (hSrc "i64" "i32" "let x = h(); 0;").toUTF8) &&
  undecided "function 1: type mismatch" (compile {} (hSrc "i64" "i32" "let x = h(); 0;").toUTF8)
-- Outside the plan (a string condition), the same shape gives the unplanned reason.
#guard undecided "function 1: type mismatch" (compileWat {} .wax
    ("#[if(t = \"x\")]\n{ fn h() -> i64 { 1; } }\n#[else]\n{ fn h() -> i32 { 1; } }\n" ++
     "#[export = \"f\"]\nfn f() -> i32 { let x = h(); 0; }\n").toUTF8) (planned := false)
-- An alias standing for different types under a literal of that alias: no longer a gap.
-- The literal `1` takes `word`, which is `i64` or `i32`, so it has no single form; upstream
-- rejects it at 5:29 (byte 87), and so does the configuration-form check.
#guard match compileWat {} .wax
    "#[if(p)]\n{ type word = i64; }\n#[else]\n{ type word = i32; }\nfn f(n: word) -> word { n + 1; }\n".toUTF8 with
  | .error (.typing m) => m == "87-88: This literal takes the type of the type alias `word` and has no single WebAssembly form: the alias stands for different types under a conditional annotation."
  | _ => false
-- A configuration that fails on its own is rejected, decisively: `m.size()` is `i64`
-- under `p`, returned as `i32`.
#guard [compileWat {} .wax, compileWat {} .plain].all fun c =>
  match c ("#[if(p)] { memory m: i64 [1]; }\n#[else] { memory m: i32 [1]; }\n" ++
      "#[export = \"f\"]\nfn f() -> i32 { m.size(); }\n").toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- An import in one branch: with the owner plan (boolean guards, field conditionals) the
-- else-branch is typed in its owner run's environment, which holds the import, so `y`
-- is `eqref`, as upstream (`stitch.py`: `import_branch.wax`).
def importBranch : String :=
  "#[if(p)] { fn h() -> &?any { null; } }\n" ++
  "#[else] { import \"env\" fn h() -> &?eq; #[export = \"f\"] fn f() { let y = h(); } }\n"
#guard (compileWat {} .wax importBranch.toUTF8).toOption.map
  (·.splitOn "(local $y eqref)" |>.length) == some 2
-- The acceptance guard (`checkStitchedCommuting`) where the plan is not modelled (a
-- string condition): `branchScope` does not shadow the import, the combined output types
-- `y` as `anyref` and validates, the heuristic admits it, and the guard refuses it.
-- `--desugar` gives upstream's refusal.
def importBranchStr : String :=
  "#[if(t = \"x\")] { fn h() -> &?any { null; } }\n" ++
  "#[else] { import \"env\" fn h() -> &?eq; #[export = \"f\"] fn f() { let y = h(); } }\n"
#guard match compileWat {} .wax importBranchStr.toUTF8 with
  | .error (.unsupported "module" m) => m ==
    "the combined output, resolved in a configuration, differs from that configuration's own lowering; owner-run selection is not implemented (module lane)"
  | _ => false
#guard match compileWat {} .plain importBranchStr.toUTF8 with
  | .error (.resolve m) => m == "A conditional annotation cannot be desugared to plain WebAssembly text."
  | _ => false
-- The same shape with a defined `h` in each branch is shadowed, commutes, and is accepted
-- (`wax` v0.3.0: `(local $y eqref)`).
#guard (compileWat {} .wax ("#[if(p)] { fn h() -> &?any { null; } }\n" ++
  "#[else] { fn h() -> &?eq { null; } #[export = \"f\"] fn f() { let y = h(); } }\n").toUTF8).toOption.map
  (·.splitOn "(local $y eqref)" |>.length) == some 2
-- Type definitions inside branches, each branch with its own (`wax` v0.3.0: the same
-- WAT, byte for byte).
#guard (compileWat {} .wax ("#[if(p)]\n{ type pt = { x: i32 }; }\n#[else]\n{ type pt = { x: i64 }; }\n" ++
  "#[export = \"f\"]\nfn f(a: &pt) {}\n").toUTF8).toOption ==
  some ("(@if $p\n  (@then (type $pt (struct (field $x i32))))\n  (@else (type $pt (struct (field $x i64))))\n)\n" ++
    "(func $f (export \"f\") (param $a (ref $pt)))\n")
-- Shared code using a field only one branch's type has: rejected in that configuration.
#guard match compileWat {} .wax ("#[if(p)]\n{ type pt = { x: i32 }; }\n#[else]\n{ type pt = { y: i32 }; }\n" ++
    "#[export = \"f\"]\nfn f(a: &pt) -> i32 { a.x; }\n").toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- Imports inside branches. An import after a definition it does not exclude moves to
-- the front with its guard (`reorder_imports`): `(@if $p (@then (import …)))` before
-- `(func $d)`, as the reference prints it.
#guard match compileWat {} .wax ("fn d() {}\n#[if(p)]\n{ import \"env\" { fn log(x: i32); } }\n" ++
    "#[export = \"f\"]\nfn f() { #[if(p)] { log(1); } }\n").toUTF8 with
  | .ok w => w.startsWith "(@if $p (@then (import \"env\" \"log\" (func $log (param $x i32)))))\n(func $d)"
  | .error _ => false
-- An import in one branch and a definition of the same name in the other exclude each
-- other: no reordering.
#guard match compileWat {} .wax ("#[if(p)]\n{ fn k() {} }\n#[else]\n{ import \"env\" { fn k(); } }\n" ++
    "#[export = \"f\"]\nfn f() { k(); }\n").toUTF8 with
  | .ok w => w.startsWith "(@if $p (@then (func $k)) (@else (import \"env\" \"k\" (func $k))))"
  | .error _ => false
-- Segments inside branches (`wax` v0.3.0: the same WAT, byte for byte), typed in order.
#guard (compileWat {} .wax ("memory m: i32 [1];\n#[if(p)]\n{ data d1 @ m[0] = \"ab\"; }\n" ++
  "#[else]\n{ data d1 @ m[0] = \"cd\"; }\n").toUTF8).toOption ==
  some ("(memory $m 1)\n(@if $p\n  (@then (data $d1 (memory $m) (i32.const 0) \"ab\"))\n" ++
    "  (@else (data $d1 (memory $m) (i32.const 0) \"cd\"))\n)\n")
#guard (compileWat {} .wax "#[if(p)]\n{ memory m: i32 { data _ @ [0x20000] = \"end\"; } }\n".toUTF8).toOption ==
  some "(@if $p (@then (memory $m 3) (data (memory $m) (i32.const 0x20000) \"end\")))\n"
-- A segment offset sees only the globals declared before it, as upstream: a later
-- global is unbound, with or without a conditional.
#guard ["memory m: i32 [1];\ndata d1 @ m[g] = \"ab\";\nconst g: i32 = 4;\n",
        "memory m: i32 [1];\n#[if(p)]\n{ data d1 @ m[g] = \"ab\"; }\nconst g: i32 = 4;\n"].all fun src =>
  match compileWat {} .wax src.toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- A module-wide annotation inside a branch is upstream's error, in every mode.
#guard [compileWat {} .wax "#[if(p)]\n{ #![module = \"x\"] }\nfn f() {}\n".toUTF8,
        compileWat {} .plain "#[if(p)]\n{ #![feature = \"custom-descriptors\"] }\nfn f() {}\n".toUTF8].all fun
  | .error (.typing m) => (m.splitOn "must appear at the top level, not inside a conditional").length == 2
  | _ => false
-- The check runs on the specialized module, as upstream's (`apply_declared_features`
-- at typing, after `-D`): a branch `-D` selects is spliced in, so its annotation is a
-- top-level one and applies; a dropped branch is gone. Compared with `wax` v0.3.0.
def nameInBranch : String := "#[if(p)]\n{ #![module = \"x\"] }\nfn f() {}\n"
#guard (compileWat { defines := [("p", .bool true)] } .plain nameInBranch.toUTF8).toOption ==
  some "(module $x (func $f))\n"
#guard (compileWat { defines := [("p", .bool false)] } .plain nameInBranch.toUTF8).toOption ==
  some "(func $f)\n"
-- A selected feature declaration is applied, so an unknown name is reported as such.
#guard match compileWat { defines := [("p", .bool true)] } .wax
    "#[if(p)]\n{ #![feature = \"stack-switching\"] }\nfn f() {}\n".toUTF8 with
  | .error (.typing m) => m.startsWith "Unknown feature 'stack-switching'"
  | _ => false
-- Contradictory and nested guards: fully resolved, the inner branch is dropped (`-D p`)
-- or the outer one is (`-D p=false`); left open, the misplacement is reported, also with
-- only an unrelated variable defined, and with only the outer one (`-D p`) for `q`.
def contraName : String := "#[if(p)]\n{ #[if(not(p))]\n{ #![module = \"x\"] } }\nfn f() {}\n"
def nestedName : String := "#[if(p)]\n{ #[if(q)]\n{ #![module = \"x\"] } }\nfn f() {}\n"
def misplaced : Except Error String → Bool
  | .error (.typing m) => (m.splitOn "must appear at the top level, not inside a conditional").length == 2
  | _ => false
#guard [true, false].all fun b =>
  (compileWat { defines := [("p", .bool b)] } .plain contraName.toUTF8).toOption == some "(func $f)\n"
#guard [({} : Options), { defines := [("q", .bool true)] }].all fun o =>
  misplaced (compileWat o .wax contraName.toUTF8)
#guard misplaced (compileWat { defines := [("p", .bool true)] } .wax nestedName.toUTF8)
#guard (compileWat { defines := [("p", .bool true), ("q", .bool true)] } .plain nestedName.toUTF8).toOption ==
  some "(module $x (func $f))\n"
-- The misplacement comes before a type error elsewhere, earlier or later in the source.
#guard ["#[if(p)]\n{ #![module = \"x\"] }\nfn f() -> i32 { 1.5; }\n",
        "fn f() -> i32 { 1.5; }\n#[if(p)]\n{ #![module = \"x\"] }\n"].all fun src =>
  misplaced (compileWat {} .wax src.toUTF8) && misplaced (compile {} src.toUTF8 |>.map hex)
-- In-order segments may use an earlier imported or defined global, top level or in a
-- branch (`wax` v0.3.0 accepts; `-f wasm` byte-identical with `-D p` and `-D p=false`).
def segInOrder : String :=
  "import \"env\" const base: i32;\nmemory m: i32 [1];\nconst off: i32 = 8;\n" ++
  "data d0 @ m[base] = \"xy\";\n#[if(p)] { data d1 @ m[off] = \"ab\"; }\n" ++
  "#[else] { data d1 @ m[base] = \"cd\"; }\nfn a() {}\ntable t: &?func [4];\n" ++
  "#[if(p)] { elem e: &?func @ t[off] = [a]; }\n"
#guard (compileWat {} .wax segInOrder.toUTF8).toOption.isSome
#guard [true, false].all fun b => (compile { defines := [("p", .bool b)] } segInOrder.toUTF8).toOption.isSome
-- A global defined in the branch before the segment is in scope; after it, unbound.
#guard (compileWat {} .wax ("import \"env\" const base: i32;\nmemory m: i32 [1];\n" ++
  "#[if(p)] { const off: i32 = 8; data d1 @ m[off] = \"ab\"; }\n#[else] { data d1 @ m[base] = \"cd\"; }\n").toUTF8).toOption.isSome
#guard match compileWat {} .wax
    "memory m: i32 [1];\n#[if(p)] { data d1 @ m[off] = \"ab\"; const off: i32 = 8; }\n".toUTF8 with
  | .error (.typing _) => true
  | _ => false

-- An anonymous `_ = e` (a drop) in a branch binds nothing and is allowed (upstream's
-- `check_let_in_conditionals`): `(@if $a (@then i32.add) (@else drop))`.
#guard match compileWat {} .wax
    "fn f(x: i32, y: i32) -> i32 {\n    x; y;\n    #[if(a)] { _ + _; } #[else] { _ = _; }\n}\n".toUTF8 with
  | .ok w => (w.splitOn "(@if $a (@then i32.add) (@else drop))").length == 2
  | .error _ => false
-- A global declared with different types per branch, used inside each branch: accepted.
#guard (compileWat {} .wax ("#[if(p)]\n{ const g: i64 = 1; fn u() -> i64 { g; } }\n" ++
  "#[else]\n{ const g: i32 = 1; fn u() -> i32 { g; } }\n").toUTF8).toOption.isSome
-- With `-D`, the conditional is resolved before lowering.
#guard match compile { defines := [("debug", .bool true)] } "#[if(debug)] { fn f() {} }".toUTF8 with
  | .ok _ => true
  | _ => false

-- A type error is a rejection, not unsupported.
#guard match compile {} "fn f() -> i32 { 1.5; }".toUTF8 with
  | .error (.typing _) => true
  | _ => false

-- The output is validated before it is written (`Validate.checkModule`, T5): exact
-- references validate with custom descriptors enabled, and are invalid without them.
def exactSrc : String := "type ft = fn(i32) -> i32;\nimport \"env\" { fn g: !ft; }\nfn rg() -> &!ft { g; }\n"
def cdOpts : Options := { features := [(.customDescriptors, true)] }
#guard match frontEndString cdOpts exactSrc with
  | .ok m => match toOutput cdOpts m with
    | .ok out => (validate true out).toOption.isSome && match validate false out with
      | .error (.invalid _) => true
      | _ => false
    | .error _ => false
  | .error _ => false

-- Repeated parameter names (`check_unique_param_names`) on every declaration path, each
-- checked against `wax` v0.3.0 (`-f wasm`): the reference rejects all six with "Several
-- parameters have the same name", at the repeated name (the byte offsets below are its
-- `line:col` positions), and accepts the controls with identical core sections.
def dupAt (src : String) (msg : String) : Bool :=
  match compile {} src.toUTF8 with
  | .error (.typing m) => m == msg
  | _ => false
#guard dupAt "fn f(x: i32, x: i32) -> i32 { x; }\n" "13-14: Several parameters have the same name 'x'."
#guard dupAt "tag t(a: i32, a: i32);\n" "14-15: Several parameters have the same name 'a'."
#guard dupAt "import \"env\" fn g(a: i32, a: i32);\n" "26-27: Several parameters have the same name 'a'."
#guard dupAt "import \"env\" { fn g(a: i32, a: i64); fn h(b: i32); }\n"
  "28-29: Several parameters have the same name 'a'."
#guard dupAt "import \"env\" { tag e(a: i32, a: i32); }\n" "29-30: Several parameters have the same name 'a'."
#guard dupAt "type ft = fn(a: i32, a: i32) -> i32;\n" "21-22: Several parameters have the same name 'a'."
-- Controls: distinct names on every path, and unnamed parameters, are accepted.
#guard (compile {} ("tag t(a: i32, b: i32);\nimport \"env\" { fn g(a: i32, b: i32); }\n" ++
  "type ft = fn(a: i32, b: i32) -> i32;\nfn f(a: i32, b: i32) -> i32 { a; }\n").toUTF8).toOption.isSome
#guard (compile {} "type ft = fn(i32, i32) -> i32;\ntag t(i32, i32);\n".toUTF8).toOption.isSome

-- Owner-run stitching. Upstream takes each branch's declarations from the run that owns
-- it; our lowering approximates this with branch-scoped declarations, a heuristic. A
-- failure of the combined output is never decisive, so these upstream acceptances, which
-- were false rejections before, are unsupported. Upstream v0.3.0 accepts all three
-- sources below (with and without `-D q`).
def unsupportedModule : Except Error String → Bool
  | .error (.unsupported "module" _) => true
  | _ => false
-- `h` typed differently under complementary guards, used by correlated sibling guards.
def ownerSiblings : String :=
  "#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
  "#[export = \"f\"]\nfn f() { #[if(p)] { _ = h() + 1; } #[else] { _ = h() + 1; } }\n"
-- An inner branch selecting `h` through an earlier condition.
def ownerInner : String :=
  "#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
  "#[if(q)] { #[export = \"f\"] fn f() { #[if(not(p))] { _ = h() + 1; } } }\n"
-- The preferred then-branch is inconsistent, so the primary run takes the else branch.
def ownerInconsistent : String :=
  "#[if(all(p, not(p)))] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
  "#[export = \"f\"]\nfn f() -> i32 { h() + 1; }\n"
-- Siblings and the inner branch have statement-level conditionals (upstream's `Body`
-- items). With them in the owner plan, each statement branch is elaborated in its owner
-- run's environment: `i64.add` under `$p`, `i32.add` under its complement, as upstream
-- (the same Wax WAT tokens, in order; `stitch.py`: `siblings.wax`, `inner.wax`).
#guard (compileWat {} .wax ownerSiblings.toUTF8).toOption == some
  ("(@if $p\n  (@then (func $h (result i64) i64.const 1))\n  (@else (func $h (result i32) i32.const 1))\n)\n" ++
   "(func $f (export \"f\")\n  (@if $p\n    (@then call $h i64.const 1 i64.add drop)\n" ++
   "    (@else call $h i32.const 1 i32.add drop))\n)\n")
#guard (compileWat {} .wax ownerInner.toUTF8).toOption == some
  ("(@if $p\n  (@then (func $h (result i64) i64.const 1))\n  (@else (func $h (result i32) i32.const 1))\n)\n" ++
   "(@if $q\n  (@then\n    (func $f (export \"f\")\n      (@if (not $p) (@then call $h i32.const 1 i32.add drop))))\n)\n")
#guard [ownerSiblings, ownerInner].all fun src =>
  (compileWat { defines := [("q", .bool true)] } .wax src.toUTF8).toOption.isSome
-- The inconsistent then-branch: the primary run takes the else branch (`h: i32`) for
-- `f`, and a forced run owns the dead then-branch, as upstream (the same Wax WAT tokens,
-- in order, `stitch.py`: `inconsistent.wax`).
#guard [({} : Options), { defines := [("q", .bool true)] }].all fun o =>
  (compileWat o .wax ownerInconsistent.toUTF8).toOption ==
    some ("(@if (and $p (not $p))\n  (@then (func $h (result i64) i64.const 1))\n" ++
      "  (@else (func $h (result i32) i32.const 1))\n)\n" ++
      "(func $f (export \"f\") (result i32)\n  call $h\n  i32.const 1\n  i32.add\n)\n")
-- Fully defined, each source is a plain single configuration and compiles.
#guard [ownerSiblings, ownerInner, ownerInconsistent].all fun src =>
  [true, false].all fun b =>
    (compileWat { defines := [("p", .bool b), ("q", .bool true)] } .plain src.toUTF8).toOption.isSome
-- The `p` configuration fails on its own (`m.size()` is `i64`, returned as `i32`), so
-- the rejection is decisive (upstream rejects too).
def memoryBranches : String :=
  "#[if(p)] { memory m: i64 [1]; }\n#[else] { memory m: i32 [1]; }\n"
#guard match compileWat {} .wax (memoryBranches ++ "#[export = \"f\"]\nfn f() -> i32 { m.size(); }\n").toUTF8 with
  | .error (.typing _) => true
  | _ => false
-- Branch-local memories shadow those of the other branch.
#guard (compileWat {} .wax ("#[if(p)] { memory m: i64 [1]; fn g() -> i64 { m.size(); } }\n" ++
  "#[else] { memory m: i32 [1]; fn g() -> i32 { m.size(); } }\n").toUTF8).toOption.isSome

-- A pass of the stitched output does not show that each use selected upstream's
-- declaration. Here the primary run skips the inconsistent then-branch, so upstream types
-- `y` as `eqref`; the then-first union would give `anyref`, which also validates (see
-- `stitchedAt` below). With the owner plan the code outside is typed in the primary
-- run's environment: `eqref`, as upstream.
#guard [({} : Options), { defines := [("q", .bool true)] }].all fun o => (compileWat o .wax ("#[if(all(p, not(p)))] { fn h() -> &?any { null; } }\n" ++
    "#[else] { fn h() -> &?eq { null; } }\n#[export = \"f\"]\nfn f() { let y = h(); }\n").toUTF8).toOption.map
    (·.splitOn "(local $y eqref)" |>.length) == some 2
-- Duplicates sharing one header pass the header filter (an unproved acceptance filter)
-- and the commutation guard, and are accepted. `wax` v0.3.0 accepts too; `stitch.py`
-- (`interchangeable.wax`) compares the outputs in order, resolved per assignment.
#guard (compileWat {} .wax ("#[if(a)] { fn h() -> i32 { 1; } }\n#[if(not(a))] { fn h() -> i32 { 2; } }\n" ++
  "#[export = \"f\"]\nfn f() -> i32 { #[if(a)] { h(); } #[else] { h() + 1; } }\n").toUTF8).toOption.isSome

-- Nested reorder (#8113): an unconditional definition, then an outer guard holding nested
-- imports and non-import leaves, with a surviving else. Upstream's `reorder_imports` moves
-- each import leaf first under its full guard path; compared with `wax` v0.3.0, the output
-- has the same tokens in the same order (the global's initializer is printed flat and the
-- line broken, a layout difference only), and also with `-D a`, `-D b=false` and both.
def nestedReorder : String :=
  "fn u() {}\n#[if(a)] {\n  #[if(b)] { import \"env\" fn i1(); fn g() {} }\n" ++
  "  #[else] { import \"env\" fn i2(); const x: i32 = 0; }\n  import \"env\" fn i4();\n  fn k() {}\n}\n" ++
  "#[else] { import \"env\" fn i3(); fn m() {} }\n"
#guard (compileWat {} .wax nestedReorder.toUTF8).toOption == some
  ("(@if $a (@then (@if $b (@then (import \"env\" \"i1\" (func $i1))))))\n" ++
   "(@if $a (@then (@if $b (@then) (@else (import \"env\" \"i2\" (func $i2))))))\n" ++
   "(@if $a (@then (import \"env\" \"i4\" (func $i4))))\n" ++
   "(@if $a (@then) (@else (import \"env\" \"i3\" (func $i3))))\n(func $u)\n" ++
   "(@if $a (@then (@if $b (@then (func $g)))))\n" ++
   "(@if $a\n  (@then (@if $b (@then) (@else (global $x i32 i32.const 0))))\n)\n" ++
   "(@if $a (@then (func $k)))\n(@if $a (@then) (@else (func $m)))\n")
-- Partially defined, the surviving branch keeps its leaves and their order.
#guard (compileWat { defines := [("a", .bool true), ("b", .bool false)] } .plain
  nestedReorder.toUTF8).toOption == some
  "(import \"env\" \"i2\" (func $i2))\n(import \"env\" \"i4\" (func $i4))\n(func $u)\n(global $x i32\n  i32.const 0\n)\n(func $k)\n"

-- Commutation of the combined lowering, without the acceptance checks (`heuristicAdmits`,
-- `checkStitchedCommuting`, which applies this check inside the pipeline):
-- the combined output with its `(@if …)` resolved under a boolean assignment, against the
-- module compiled with that assignment as `-D`. `tests/wax-full/text/stitch.py` shows
-- the reference commutes on these sources (its stitched output, resolved, equals its
-- `-D` compile), so where the combined lowering does not, it selects differently from
-- upstream: a false rejection where the result is invalid, a different output where it
-- is valid. The gate keeps both unsupported; owner-run provenance, or per-path
-- elaboration state, is what would close them.
def boolAt (env : List (String × Bool)) : Target.Text.Cond → Bool
  | .var n => (env.lookup n).getD false
  | .not c => !boolAt env c
  | .and cs => cs.attach.all fun ⟨c, _⟩ => boolAt env c
  | .or cs => cs.attach.any fun ⟨c, _⟩ => boolAt env c
  | _ => false
def stitchedAt (src : String) (env : List (String × Bool)) : Option String := do
  let m ← (frontEnd {} src.toUTF8).toOption
  let t ← (Lower.lowerModule m (moduleOptions {})).toOption
  (Wat.renderModule .plain (specializeText (boolAt env) t)).toOption
def specializedAt (src : String) (env : List (String × Bool)) : Option String :=
  (compileWat { defines := env.map fun (n, b) => (n, .bool b) } .plain src.toUTF8).toOption
-- Both sides must compile: two failures (`none == none`) are not commutation.
def commutesAt (src : String) (env : List (String × Bool)) : Bool :=
  match stitchedAt src env, specializedAt src env with
  | some a, some b => a == b
  | _, _ => false
-- Where it does not commute, both sides compiled, so the difference is real.
def differsAt (src : String) (env : List (String × Bool)) : Bool :=
  match stitchedAt src env, specializedAt src env with
  | some a, some b => a != b
  | _, _ => false
-- A valid but different result: under `p = false` (the only configuration) the combined
-- output types `y` as `anyref`, the `-D p=false` compile (and upstream) as `eqref`.
def subtypeSrc : String :=
  "#[if(all(p, not(p)))] { fn h() -> &?any { null; } }\n" ++
  "#[else] { fn h() -> &?eq { null; } }\n#[export = \"f\"]\nfn f() { let y = h(); }\n"
#guard (stitchedAt subtypeSrc [("p", false)]).map (·.splitOn "(local $y anyref)" |>.length) == some 2
#guard (specializedAt subtypeSrc [("p", false)]).map (·.splitOn "(local $y eqref)" |>.length) == some 2
#guard differsAt subtypeSrc [("p", false)] && differsAt subtypeSrc [("p", true)]
-- Correlated siblings: the combined output does not commute under `p = false` (the
-- then-branch's `h` types the shared `f`'s `#[else]` call as `i64`), a false rejection.
#guard differsAt ownerSiblings [("p", false)] && commutesAt ownerSiblings [("p", true)]
-- Where the gate admits the output, it commutes in every configuration.
#guard [nestedReorder].all fun src =>
  [false, true].all fun a => [false, true].all fun b => commutesAt src [("a", a), ("b", b)]
#guard [false, true].all fun a => commutesAt
  ("#[if(a)] { fn h() -> i32 { 1; } }\n#[if(not(a))] { fn h() -> i32 { 2; } }\n" ++
   "#[export = \"f\"]\nfn f() -> i32 { #[if(a)] { h(); } #[else] { h() + 1; } }\n") [("a", a)]

-- The owner plan (`Conditions.plan`, upstream's `Cond_plan`), on the correlated fixtures:
-- `(runs, owner of each branch in source order)`.
def planOf (src : String) : Option (Nat × List Nat) := do
  let m ← (frontEndString {} src).toOption
  let conds := openConds m
  let vars ← (conds.foldlM Conditions.scan []).toOption
  let configs ← (Conditions.configurations vars conds).toOption
  let is := Conditions.items m
  let p := Conditions.plan vars configs is
  (Conditions.branches is).mapM (fun (k, side) => p.owner k side) |>.map (p.runs, ·)
-- `#[if(p)] h:i64 #[else] h:i32` and `#[if(not(p))] f`: run 0 takes `p` (then), run 1
-- (`not p`) owns the else-branch and the second conditional's then-branch.
#guard planOf ("#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
  "#[if(not(p))] { fn f() -> i32 { h() + 1; } }\n") == some (2, [0, 1, 1])
-- An inconsistent then-branch: run 0 takes the else branch; no world reaches the
-- then-branch, so Phase B forces it (run 1).
#guard planOf ownerInconsistent == some (2, [1, 0])
-- Nested: the inner then-branch under `not(p)` is owned by the run that first takes
-- the outer then-branch with `not p` satisfiable inside it.
#guard planOf "#[if(q)] { #[if(not(p))] { fn g() {} } #[else] { fn g() {} } }\n" == some (2, [0, 0, 1])
-- `Body` items: the statement-level `#[if(p)]`/`#[else]` in `f` (correlated siblings) is
-- decided after the field-level conditionals, with the same assumption: run 0 (`p`)
-- owns both then-branches, run 1 (`not p`) both else-branches.
#guard planOf ownerSiblings == some (2, [0, 1, 0, 1])
-- Owner globals: with owner scopes a branch sees the globals its owner run's selection
-- holds (its imported globals, and the globals defined on the branches it takes), not
-- the enclosing run's running list (`cond/owner/global_import.wax`, `global_select.wax`,
-- `global_inferred.wax` in `stitch.py`). An imported global in the else-branch:
#guard (compileWat {} .wax ("#[if(p)] { const g: i64 = 1; }\n" ++
  "#[else] { import \"env\" const g: i32; #[export = \"f\"] fn f() -> i32 { g; } }\n").toUTF8).toOption == some
  ("(@if $p\n  (@then (global $g i64 i64.const 1))\n  (@else\n    (import \"env\" \"g\" (global $g i32))\n" ++
   "    (func $f (export \"f\") (result i32) global.get $g))\n)\n")
-- Globals inferred as `i32` and `f64` per branch, each used under a later guard its
-- owner selects.
#guard (compileWat {} .wax ("#[if(p)] { const g = 1; }\n#[else] { const g = 2.5; }\n" ++
  "#[if(not(p))] { #[export = \"f\"] fn f() -> f64 { g; } }\n#[if(p)] { #[export = \"k\"] fn k() -> i32 { g; } }\n").toUTF8).toOption.isSome

-- Stack heights: with owner scopes the code after a statement-level `#[if]` continues
-- with the exit stack of the side the current run selects, as upstream types each run
-- along its own path (`cond/owner/height*.wax` in `stitch.py`).
#guard (compileWat {} .wax "fn f(x: i32) -> i32 {\n    #[if(a)] { x; }\n    #[if(not(a))] { 3; }\n}\n".toUTF8).toOption ==
  some "(func $f (param $x i32) (result i32)\n  (@if $a (@then local.get $x))\n  (@if (not $a) (@then i32.const 3))\n)\n"
-- The end-of-body retry is narrowed to Phase B's forced runs (`OwnerScopes.forced`). In
-- `height`, Phase A has run 0 only (`a`); the `not(a)` then-branch is reached by forced
-- run 1, which replays `a` and so leaves two values: it alone may skip the end check.
-- With no run marked forced, the same failure is the lowering's error (fail closed).
def heightSrc : String := "fn f(x: i32) -> i32 {\n    #[if(a)] { x; }\n    #[if(not(a))] { 3; }\n}\n"
def scopesOf (src : String) : Option (Module Loc × Lower.OwnerScopes) := do
  let m ← (frontEndString {} src).toOption
  let conds := openConds m
  let vars ← (conds.foldlM Conditions.scan []).toOption
  let configs ← (Conditions.configurations vars conds).toOption
  let os ← (ownerScopes? m vars configs).toOption.join
  pure (m, os)
#guard (scopesOf heightSrc).map (fun (_, os) => (os.runs, os.forced 0, os.forced 1, os.forced os.runs)) ==
  some (2, false, true, false)
#guard match scopesOf heightSrc with
  | some (m, os) => (Lower.lowerModule m { owners := some os }).toOption.isSome &&
      match Lower.lowerModule m { owners := some { os with forced := fun _ => false } } with
      | .error msg => msg == "0-68: the body leaves 2 values, the function returns 1"
      | .ok _ => false
  | none => false
-- A Phase A run is not retried. Here run 1 (`not a`, a world) leaves `x` and `7`, and
-- upstream rejects the module ("This value remains on the stack"). The broad retry
-- (every run treated as forced) used to lower it anyway. Now the combined lowering fails
-- with run 1's error, and the pipeline's rejection is unchanged.
def phaseAEndSrc : String := "fn f(x: i32) -> i32 {\n    x;\n    #[if(a)] { _ + 1; } #[else] { _; 7; }\n}\n"
#guard match scopesOf phaseAEndSrc with
  | some (m, os) => os.runs == 2 && !(os.forced 0) && !(os.forced 1) && !(os.forced os.runs) &&
      (Lower.lowerModule m { owners := some { os with forced := fun _ => true } }).toOption.isSome &&
      match Lower.lowerModule m { owners := some os } with
      | .error msg => msg == "0-72: the body leaves 2 values, the function returns 1"
      | .ok _ => false
  | none => false
#guard match compileWat {} .wax phaseAEndSrc.toUTF8 with
  | .error (.typing m) => m == "0-72: the body leaves 2 values, the function returns 1"
  | _ => false
-- Adversarial: the retry cannot turn a genuine replay failure into an acceptance. Run 1
-- (`not p`) keeps its own path through `f` but selects the field-level then-branch, so its
-- `g` is the `i64` global; every run is marked forced. Its `let y: i32 = g;` fails in the middle of the body, not at its end:
-- the partial elaboration repeats the body and fails there too, so the lowering fails.
-- With the plan's own scopes the module lowers.
def replayMismatchSrc : String :=
  "#[if(p)] { const g: i64 = 1; }\n#[else] { const g: i32 = 2; }\n" ++
  "fn f() -> i32 { #[if(p)] { 0; } #[else] { let y: i32 = g; y; } }\n"
#guard match scopesOf replayMismatchSrc with
  | some (m, os) => (Lower.lowerModule m { owners := some os }).toOption.isSome &&
      match Lower.lowerModule m { owners := some { os with
          runSelection := fun r k => if k.start == 0 then some true else os.runSelection r k,
          forced := fun _ => true } } with
      | .error msg => msg == "116-117: type mismatch"
      | .ok _ => false
  | none => false
-- Outside the plan (a string condition), differing heights stay unsupported, exactly.
#guard match compileWat {} .wax "fn f(x: i32) -> i32 {\n    #[if(t = \"x\")] { x; }\n    #[if(t != \"x\")] { 3; }\n}\n".toUTF8 with
  | .error (.unsupported "module" m) =>
    m == "26-47: not lowered yet: the branches of a conditional statement leave stacks of different heights (module lane)"
  | _ => false

-- Owner priority comes from the plan's then-preference (`Cond_plan`), not from the order
-- of the deduplicated representative configurations. For `#[if(p)]`, the first
-- configuration enumerated takes the else-branch (`p = false`), while run 0 takes the
-- satisfiable then-branch. Lowered with the plan's owner scopes, `f` types `y` with the
-- then-branch's `h` (`anyref`), as `wax` v0.3.0's stitched output does
-- (`cond/owner/primary_then.wax`). The isolated `p = false` lowering gives `eqref`, where
-- upstream itself does not commute (`stitch.py`, `REFERENCE_NONCOMMUTING`).
def primaryThen : String :=
  "#[if(p)] { fn h() -> &?any { null; } }\n#[else] { fn h() -> &?eq { null; } }\n" ++
  "#[export = \"f\"]\nfn f() { let y = h(); }\n"
def firstConfigSelects (src : String) : Option Bool := do
  let m ← (frontEndString {} src).toOption
  let conds := openConds m
  let vars ← (conds.foldlM Conditions.scan []).toOption
  let configs ← (Conditions.configurations vars conds).toOption
  let ρ ← configs.head?
  let c ← conds.head?
  pure (Conditions.eval vars ρ c)
def planLowered (src : String) : Option String := do
  let m ← (frontEndString {} src).toOption
  let conds := openConds m
  let vars ← (conds.foldlM Conditions.scan []).toOption
  let configs ← (Conditions.configurations vars conds).toOption
  let os ← (ownerScopes? m vars configs).toOption.join
  let t ← (Lower.lowerModule m { owners := some os }).toOption
  (Wat.renderModule .wax t).toOption
#guard firstConfigSelects primaryThen == some false
-- `later_global_differing_types` (the fixture whose Phase A run must be checked to its end):
-- its output with the narrowed retry, which `stitch.py` compares with `wax` v0.3.0 per
-- assignment.
#guard (compileWat {} .wax ("#[export = \"f\"]\nfn f() -> i64 { #[if(p)] { g + 1; } #[else] { 0; } }\n" ++
  "#[export = \"k\"]\nfn k() -> i32 { #[if(p)] { 0; } #[else] { g + 1; } }\n" ++
  "#[if(p)] { const g: i64 = 1; }\n#[else] { const g: i32 = 2; }\n").toUTF8).toOption == some
  ("(func $f (export \"f\") (result i64)\n  (@if $p (@then global.get $g i64.const 1 i64.add) (@else i64.const 0))\n)\n" ++
   "(func $k (export \"k\") (result i32)\n  (@if $p (@then i32.const 0) (@else global.get $g i32.const 1 i32.add))\n)\n" ++
   "(@if $p\n  (@then (global $g i64 i64.const 1))\n  (@else (global $g i32 i32.const 2))\n)\n")
-- `primary_then` has no forced run: both runs are Phase A worlds.
#guard (scopesOf primaryThen).map (fun (_, os) => (os.runs, (List.range os.runs).any os.forced)) == some (2, false)
#guard (planLowered primaryThen).map (·.splitOn "(local $y anyref)" |>.length) == some 2
-- With owner-run parity (below), the pipeline accepts it, with the primary run's
-- `anyref`, as upstream's stitched output.
#guard (compileWat {} .wax primaryThen.toUTF8).toOption.map (·.splitOn "(local $y anyref)" |>.length) == some 2

-- Fail-closed owner replay (`Elab.Config.replay`): a body is elaborated per run, and
-- every failure to supply a branch is reported, never filled from another run's path.
def lowerWithOwners (src : String) (os : Lower.OwnerScopes) : Except String Bool := do
  let m ← match frontEndString {} src with | .ok m => pure m | .error _ => throw "parse"
  discard <| Lower.lowerModule m { owners := some os }
  return true
def stmtSrc' : String := "fn f(x: i32) -> i32 { #[if(p)] { x; } #[else] { 1; } }\n"
-- The lowered run reaches a statement it has no decision for.
#guard match lowerWithOwners stmtSrc' { primary := fun _ => none, owner := fun _ _ => none } with
  | .error msg => (msg.splitOn "a run replays past a conditional it does not reach").length == 2 &&
      (classify msg matches .unsupported "module" _)
  | .ok _ => false
-- The lowered run takes the then-branch, but no run recorded the else-branch.
#guard match lowerWithOwners stmtSrc' { primary := fun _ => some true, owner := fun _ _ => none } with
  | .error msg => (msg.splitOn "no owner-run elaboration recorded for a branch").length == 2 &&
      (classify msg matches .unsupported "module" _)
  | .ok _ => false
-- The owner run's environment cannot be collected: run 1's selection keeps `g`, whose type
-- `t` is declared only in the branch it drops. The failure names that run's environment.
#guard match lowerWithOwners
    ("#[if(q)] { type t = fn() -> i32; }\nfn g: t { 1; }\n" ++ stmtSrc')
    { primary := fun _ => some true, owner := fun _ _ => some (fun _ => some true),
      ownerRun := fun k _ => if k.start == 0 then some 0 else some 1,
      runSelection := fun r _ => some (r == 0) } with
  | .error msg => (msg.splitOn "not lowered yet: the environment of owner run 1 cannot be collected").length == 2 &&
      (classify msg matches .unsupported "module" _)
  | .ok _ => false

-- Owner replay end to end (`cond/owner/stack_eqtype.wax`): exits of equal height and
-- types `i32` / `i64`, each consumed by a branch its own run owns. Each run elaborates
-- its own side, so the consumers are `i32.add` and `i64.add`, as `wax` v0.3.0 prints.
#guard (compileWat {} .wax ("fn f(x: i32, z: i64) {\n    #[if(a)] { x; }\n    #[else] { z; }\n" ++
  "    #[if(a)] { _ = _ + 1; }\n    #[else] { _ = _ + 2; }\n}\n").toUTF8).toOption.map
  (fun w => (w.splitOn "i32.const 1 i32.add").length == 2 && (w.splitOn "i64.const 2 i64.add").length == 2) == some true

-- Replay with a run's own rolling globals (`cond/owner/replay_globals.wax`): `g` is `i64`
-- under `p` and `i32` otherwise; the statement `#[else]` in the top-level `f` is owned
-- by run 1 (`not p`), which sees its own `g`, so the branch is `i32.add`, as upstream.
#guard (compileWat {} .wax ("#[if(p)] { const g: i64 = 1; }\n#[else] { const g: i32 = 2; }\n" ++
  "#[export = \"f\"]\nfn f() -> i32 { #[if(p)] { 0; } #[else] { g + 1; } }\n").toUTF8).toOption ==
  some ("(@if $p\n  (@then (global $g i64 i64.const 1))\n  (@else (global $g i32 i32.const 2))\n)\n" ++
    "(func $f (export \"f\") (result i32)\n  (@if $p (@then i32.const 0) (@else global.get $g i32.const 1 i32.add))\n)\n")

-- The owner-mode guard for a conditional in a global initializer, reached directly: the
-- `do` block parses (only typing rejects it, "Only constant expressions are allowed
-- here", in both compilers), so the parsed AST is lowered under owner scopes. The guard
-- fires before any elaboration; without owner scopes the same AST reaches the
-- constant-expression check instead. The supported domain is unchanged.
def globalInitBlock : String := "const g: i32 = do { #[if(p)] { 1; } #[else] { 2; } };\n"
#guard match lowerWithOwners globalInitBlock { primary := fun _ => some true, owner := fun _ _ => none } with
  | .error msg => (msg.splitOn "not lowered yet: a conditional in a global initializer under owner scopes").length == 2 &&
      (classify msg matches .unsupported "module" _)
  | .ok _ => false
#guard match frontEndString {} globalInitBlock with
  | .ok m => match Lower.lowerModule m {} with
    | .error msg => (msg.splitOn "Only constant expressions are allowed here").length == 2
    | .ok _ => false
  | .error _ => false

-- Owner-run parity in the pipeline (`ownerParity`, `Pipeline.Provenance`). `primary_then`
-- is accepted with the primary run's `anyref`, as upstream's stitched output
-- (`stitch.py` compares it); its standalone `-D p=false` output is `eqref` and stays a
-- `REFERENCE_NONCOMMUTING` entry, not a parity failure.
def parityOf (src : String) (tamper : List Provenance.Piece → List Provenance.Piece := id)
    (complete? : Option Bool := none) (runs? : Option Nat := none) :
    Option (Except String (Except String Unit)) := do
  let m ← (frontEndString {} src).toOption
  let conds := openConds m
  let vars ← (conds.foldlM Conditions.scan []).toOption
  let configs ← (Conditions.configurations vars conds).toOption
  let os ← (ownerScopes? m vars configs).toOption.join
  let os := match runs? with | some n => { os with runs := n } | none => os
  let (t, prov, complete) ← (Lower.lowerModuleProv m { owners := some os }).toOption
  pure (ownerParity {} m os t (tamper prov) (complete?.getD complete))
#guard (compileWat {} .wax primaryThen.toUTF8).toOption.map (·.splitOn "(local $y anyref)" |>.length) == some 2
#guard parityOf primaryThen == some (.ok (.ok ()))
-- A tampered provenance (the else-side attributed to the primary run) fails the parity.
#guard match parityOf primaryThen (tamper := fun
    | [.cond (o, ps) (some (_, es)), rest] => [.cond (o, ps) (some (some 0, es)), rest]
    | ps => ps) with
  | some (.ok (.error _)) => true
  | _ => false
-- The labels are anchored to the plan independently: a provenance whose side owner differs
-- from the plan's fails before any reference is consulted.
#guard match parityOf primaryThen (tamper := fun
    | [.cond (_, ps) e, rest] => [.cond (some 1, ps) e, rest]
    | ps => ps) with
  | some (.ok (.error m)) => m == "the provenance's owners differ from the plan's owners for the same conditionals"
  | _ => false
#guard match parityOf ownerSiblings (tamper := fun
    | [c, .func r [.node (_, t) e]] => [c, .func r [.node (some 1, t) e]]
    | ps => ps) with
  | some (.ok (.error m)) => m == "the provenance's owners differ from the plan's owners for the same conditionals"
  | _ => false
-- Incomplete provenance, or more runs than `parityRunBound`: not checked (the isolated
-- guard decides).
#guard match parityOf primaryThen (complete? := some false) with
  | some (.error why) => why == "the provenance does not account for every emitted field"
  | _ => false
#guard match parityOf primaryThen (runs? := some (parityRunBound + 1)) with
  | some (.error why) => why == "257 runs exceed the parity bound of 256"
  | _ => false
-- The plan-derived labels at the integration boundary (`lowerModuleProv`): the combined
-- output's pieces, and each run's reference (`referenceScopes`), for `primary_then`.
-- Run 0 (primary, `p`) owns the then-side and the top level; run 1 (`not p`) the
-- else-side. `f` holds no statement conditional.
def provOf (src : String) (reference : Option Nat) : Option (List Provenance.Piece × Bool) := do
  let m ← (frontEndString {} src).toOption
  let conds := openConds m
  let vars ← (conds.foldlM Conditions.scan []).toOption
  let configs ← (Conditions.configurations vars conds).toOption
  let os ← (ownerScopes? m vars configs).toOption.join
  let os := match reference with | some r => referenceScopes os r | none => os
  let (_, prov, complete) ← (Lower.lowerModuleProv m { owners := some os }).toOption
  pure (prov, complete)
#guard provOf primaryThen none ==
  some ([.cond (some 0, [.func 0 []]) (some (some 1, [.func 1 []])), .func 0 []], true)
#guard provOf primaryThen (some 0) ==
  some ([.cond (some 0, [.func 0 []]) (some (none, [])), .func 0 []], true)
#guard provOf primaryThen (some 1) ==
  some ([.cond (none, []) (some (some 1, [.func 1 []])), .func 1 []], true)
-- Statement-level labels from the plan (`siblings`: run 0 owns both then-sides, run 1
-- both else-sides).
#guard provOf ownerSiblings none ==
  some ([.cond (some 0, [.func 0 []]) (some (some 1, [.func 1 []])),
         .func 0 [.node (some 0, []) (some (some 1, []))]], true)
-- An attribute guard's `(@if …)` export, a conditional the plan does not own, leaves the
-- provenance incomplete: the parity is not used, and the module is accepted by the
-- isolated guard as before (`tests/wax-full/text/cond/then-only.wax`).
def thenOnlySrc : String :=
  "#[if(a)] { fn g() -> i32 { 1; } }\n#[if(b)] { const k: i32 = 2; }\n#[export]\n" ++
  "#[export = \"alias\", if(not(a))]\nfn h() -> i32 { 3; }\n"
#guard match parityOf thenOnlySrc with
  | some (.error why) => why == "the provenance does not account for every emitted field"
  | _ => false
#guard (compileWat {} .wax thenOnlySrc.toUTF8).toOption.isSome
-- The owner vector alone does not fix the shape (`Provenance.OwnerTree`). Each tampering
-- below keeps `ownerSequence` exactly, so the vector check passes, and fails the shape
-- check before any reference is consulted.
def shapeMsg : String :=
  "the provenance's conditionals differ in shape from the plan's (field and statement groups, nesting or else sides)"
/-- The provenance's owner vector is unchanged by `tamper`, and the parity fails on shape. -/
def vectorKeptShapeFails (src : String) (tamper : List Provenance.Piece → List Provenance.Piece) : Bool :=
  match provOf src none, parityOf src tamper with
  | some (prov, true), some (.ok (.error m)) =>
    tamper prov != prov && Provenance.ownerSequence (tamper prov) == Provenance.ownerSequence prov && m == shapeMsg
  | _, _ => false
def nestedOwnSrc : String := "#[if(p)] { #[if(q)] { fn a() {} } }\nfn b() {}\n"
#guard parityOf nestedOwnSrc == some (.ok (.ok ()))
-- A parent with one child, recorded as two siblings.
#guard vectorKeptShapeFails nestedOwnSrc fun
  | [.cond (o, [c]) e, rest] => [.cond (o, []) e, c, rest]
  | ps => ps
-- A then-nested conditional (no else on either), recorded as the parent's else side.
#guard vectorKeptShapeFails nestedOwnSrc fun
  | [.cond (o, [.cond (io, it) none]) none, rest] => [.cond (o, []) (some (io, it)), rest]
  | ps => ps
-- A function's statement conditional, recorded as a field-level conditional.
#guard vectorKeptShapeFails ownerSiblings fun
  | [c, .func _ [.node (o, []) (some (eo, []))]] => [c, .cond (o, []) (some (eo, []))]
  | ps => ps
-- What the trees do not identify: two sibling conditionals of the same shape and owners
-- give the same tree in either order. Their labels agree either way; which source
-- conditional sits at each position rests on the lowering's source order, not on the
-- trees (a `Piece` carries no source span).
def twoFieldSrc : String := "#[if(p)] { fn a() {} }\n#[if(p)] { fn b() {} }\n"
#guard match provOf twoFieldSrc none with
  | some ([a, b], true) => Provenance.ownerTree [b, a] == Provenance.ownerTree [a, b]
  | _ => false
-- Scope of the shape check: a global initializer's conditional. The plan's items hold it
-- as a `.body 0` group (`planTree` gives `.body [.stmt …]`), while a provenance has no
-- piece for an initializer's conditionals (`ownerTree` takes `.body` from functions only).
-- The shape check never sees such a module: owner-mode lowering stops at its guard, so no
-- provenance or parity is formed, and the compiler rejects the module through the
-- per-configuration lowering (`global_init_block.wax` in `stitch.py`, both compilers:
-- "Only constant expressions are allowed here"). Were parity reached with a provenance
-- lacking the initializer, the owner vector would already differ, before the shape.
#guard match scopesOf globalInitBlock with
  | some (m, os) =>
    (Conditions.items m matches [.body 0 _]) &&
    (planTree os false (Conditions.items m) matches [.body [.stmt ..]]) &&
    (match Lower.lowerModuleProv m { owners := some os } with
     | .error msg => (msg.splitOn "a conditional in a global initializer under owner scopes").length == 2
     | .ok _ => false) &&
    (match ownerParity {} m os {} [.leaf 0] true with
     | .ok (.error msg) => msg == "the provenance's owners differ from the plan's owners for the same conditionals"
     | _ => false)
  | none => false
#guard match compileWat {} .wax globalInitBlock.toUTF8 with
  | .error (.typing m) => (m.splitOn "Only constant expressions are allowed here").length == 2
  | _ => false
-- A reordered field order (an import after a definition, moved first) leaves the
-- provenance incomplete (`cond/owner/reorder.wax`).
#guard match frontEndString {} nestedReorder with
  | .ok m => match Lower.lowerModuleProv m {} with
    | .ok (_, _, complete) => !complete
    | .error _ => false
  | .error _ => false

-- Completeness inside a dead branch (`cond/owner/dead_nested.wax`): run 0 takes the
-- outer else; forced run 1 the dead outer then-branch and the inner else; forced run 2,
-- replaying run 1, the inner then-branch. Every branch has an owner.
#guard planOf ("#[if(all(p, not(p)))] {\n  #[if(q)] { fn a() -> i64 { 1; } }\n" ++
  "  #[else] { fn a() -> i32 { 1; } }\n  fn b() -> i32 { 2; }\n}\n#[else] { fn a() -> i32 { 3; } }\n") ==
  some (3, [1, 2, 1, 0])

-- A synthetic annotation-erasure regression for `compileDecomp`, not a decompiler round
-- trip: a parsed module is given a width claim on every node, and once the claims are
-- erased (contract v2) it compiles to the same bytes as its source.
def addSrc : String := "#[export = \"add\"]\nfn add(x: i32, y: i32) -> i32 { x + y; }\n"
#guard match frontEndString {} addSrc with
  | .ok m =>
    let claimed : Module DecompInfo := m.mapInfo fun l => { loc := l, expected := .contextual }
    (compileDecomp {} claimed).toOption.map hex == (compile {} addSrc.toUTF8).toOption.map hex &&
      (compile {} addSrc.toUTF8).toOption.isSome
  | .error _ => false

-- A function body sees globals defined after it, as upstream (its `globals` pass types
-- every global before any body); an initializer still sees only earlier globals. The
-- bytes are `wax` v0.3.0's (`wax p.wax -o p.wasm`).
#guard run "#[export = \"f\"]\nfn f() -> i32 { g; }\nconst g: i32 = 1;\n" ==
  "0061736d010000000105016000017f030201000606017f0041010b070501016600000a0601040023000b0011046e616d65010401000166070401000167"
#guard match compile {} "const a: i32 = b;\nconst b: i32 = 1;\n".toUTF8 with
  | .error (.typing m) => (m.splitOn "unbound variable `b`").length == 2
  | _ => false
-- The inferred case: a function reads `g`, defined after it with an inferred type
-- (`f64`); `wax` v0.3.0's bytes.
#guard run "#[export = \"f\"]\nfn f() -> f64 { g + 1.0; }\nconst g = 2.5;\n" ==
  "0061736d010000000105016000017c03020100060d017c004400000000000004400b070501016600000a10010e00230044000000000000f03fa00b0011046e616d65010401000166070401000167"
-- Function visibility does not extend to initializers: an initializer still sees only the
-- globals before it, inferred (`const a = b; const b = 1.5;`) or annotated with an
-- expression (`const a: i32 = b + 1;`), as upstream ("The variable 'b' is not bound").
#guard ["const a = b;\nconst b = 1.5;\n", "const a: i32 = b + 1;\nconst b: i32 = 1;\n"].all fun src =>
  match compile {} src.toUTF8 with
  | .error (.typing m) => (m.splitOn "unbound variable `b`").length == 2
  | _ => false

-- A syntax error is reported by the front end.
#guard match compile {} "fn f( {".toUTF8 with
  | .error (.parse _) => true
  | _ => false

end

-- The configuration-form check for struct field accesses (`configurationFormError`,
-- upstream's `report_configuration_forms`): forms keyed by the access's span.
def ff (sp : Nat × Nat) (t : String) (k : Nat) : Lower.FieldForm :=
  { span := sp, field := "f", typeName := t, index := k }
-- Different types, different positions: rejected, at the first such access in source order.
#guard configurationFormError [ff (9, 12) "s1" 0, ff (9, 12) "s2" 1, ff (3, 5) "s1" 0, ff (3, 5) "s2" 1] ==
  some "3-5: The field `f` is at a different position in the struct types this value has under different conditional annotations, so this access has no single WebAssembly form."
-- Different types at the same position, the same type name at different positions (a type
-- redefined per configuration), and one form only: accepted.
#guard configurationFormError [ff (3, 5) "s1" 1, ff (3, 5) "s2" 1] == none
#guard configurationFormError [ff (3, 5) "s" 0, ff (3, 5) "s" 1] == none
#guard configurationFormError [ff (3, 5) "s1" 0, ff (4, 5) "s2" 1] == none
-- The crossed case, starting with `(t₀, k₀)`: no form differs from the first in both, but
-- `(s1, 1)` and `(s2, 0)` do from each other. Rejected, in either order of the two.
#guard configurationFormError [ff (3, 5) "s1" 0, ff (3, 5) "s1" 1, ff (3, 5) "s2" 0] ==
  some "3-5: The field `f` is at a different position in the struct types this value has under different conditional annotations, so this access has no single WebAssembly form."
#guard configurationFormError [ff (3, 5) "s1" 0, ff (3, 5) "s2" 0, ff (3, 5) "s1" 1] ==
  some "3-5: The field `f` is at a different position in the struct types this value has under different conditional annotations, so this access has no single WebAssembly form."
-- Repeats that share a type or a position with every other form: accepted.
#guard configurationFormError [ff (3, 5) "s1" 0, ff (3, 5) "s1" 0, ff (3, 5) "s2" 0, ff (3, 5) "s2" 0,
  ff (3, 5) "s3" 0] == none
#guard configurationFormError [ff (3, 5) "s1" 0, ff (3, 5) "s1" 1, ff (3, 5) "s1" 2, ff (3, 5) "s1" 0] == none
-- The one-pass predicate agrees with the pairwise rule ("two forms differ in both") on
-- every group of one to five forms over two types and two positions (1364 groups).
def pairwiseConflict (fs : List Lower.FieldForm) : Bool :=
  fs.any fun a => fs.any fun b => a.typeName != b.typeName && a.index != b.index
def smallGroups : List (List Lower.FieldForm) :=
  let atoms := [ff (3, 5) "s1" 0, ff (3, 5) "s1" 1, ff (3, 5) "s2" 0, ff (3, 5) "s2" 1]
  (List.range 4).foldl (fun acc _ => acc ++ (acc.filter (·.length == acc.getLast!.length)).flatMap
    fun g => atoms.map (g ++ [·])) (atoms.map ([·]))
#guard smallGroups.length == 4 + 16 + 64 + 256 + 1024
#guard smallGroups.all fun
  | f :: rest => configurationFormError.formsConflict f rest == pairwiseConflict (f :: rest)
  | [] => true
-- Source order, not the order the forms arrive in: the later span's conflict, listed
-- first, is not the one reported; spans with equal starts are ordered by their end.
#guard configurationFormError [ff (20, 25) "s1" 0, ff (20, 25) "s2" 1, ff (7, 9) "s1" 0, ff (7, 9) "s2" 1] ==
  some "7-9: The field `f` is at a different position in the struct types this value has under different conditional annotations, so this access has no single WebAssembly form."
#guard configurationFormError [ff (7, 12) "s1" 0, ff (7, 12) "s2" 1, ff (7, 9) "s1" 0, ff (7, 9) "s2" 1] ==
  some "7-9: The field `f` is at a different position in the struct types this value has under different conditional annotations, so this access has no single WebAssembly form."

def formVerdict (src : String) : Option String :=
  match compileWat {} .wax src.toUTF8 with
  | .ok _ => some "accept"
  | .error (.typing m) => some m
  | _ => none
def formMsg (sp : String) : String :=
  sp ++ ": The field `f` is at a different position in the struct types this value has under different conditional annotations, so this access has no single WebAssembly form."
def formTypes : String := "type s1 = open { f: i32 };\ntype s2: s1 = { a: i32, f: i32 };\n" ++
  "#[if(p)] { fn make() -> &s1 { return {s1| f: 1}; } }\n#[else] { fn make() -> &s2 { return {s2| a: 1, f: 2}; } }\n"
-- Each verdict below is `wax` v0.3.0's (`stitch.py` pins upstream's `moved`/`same`):
-- an access inside a statement-level branch, and one in a field-level branch whose
-- receiver type another variable selects, are rejected;
#guard formVerdict (formTypes ++ "fn get() -> i32 { #[if(q)] { return make().f; } #[else] { return 0; } }\n") ==
  some (formMsg "208-216")
#guard formVerdict ("type s1 = open { f: i32 };\ntype s2: s1 = { a: i32, f: i32 };\n" ++
  "#[if(q)] { fn make() -> &s1 { return {s1| f: 1}; } }\n#[else] { fn make() -> &s2 { return {s2| a: 1, f: 2}; } }\n" ++
  "#[if(p)] { fn get() -> i32 { return make().f; } }\n") == some (formMsg "208-216")
-- a `struct.set` (span: the assignment);
#guard formVerdict ("type s1 = open { f: mut i32 };\ntype s2: s1 = { a: mut i32, f: mut i32 };\n" ++
  "#[if(p)] { fn make() -> &s1 { return {s1| f: 1}; } }\n#[else] { fn make() -> &s2 { return {s2| a: 1, f: 2}; } }\n" ++
  "fn put() { make().f = 3; }\n") == some (formMsg "195-207")
-- accepted: a receiver annotated with one type (`let x: &s1`), and a type redefined per
-- configuration under one name;
#guard formVerdict (formTypes ++ "fn get() -> i32 { let x: &s1 = make(); return x.f; }\n") == some "accept"
#guard formVerdict ("#[if(p)] { type s = { f: i32 }; }\n#[else] { type s = { a: i32, f: i32 }; }\n" ++
  "fn get(x: &s) -> i32 { return x.f; }\n") == some "accept"
-- a configuration's own type error comes first, as upstream reports it.
#guard formVerdict (formTypes ++ "fn get() -> i32 { return make().f; }\n#[if(not(p))] { fn bad() -> i32 { return 1.5; } }\n") ==
  some "243-253: type mismatch"

-- Conditional-alias literals and casts (upstream's `Literal_form`, `Cast_form`), in the
-- same check: forms keyed by span, rejected when one key collects two types, reported at
-- the earliest span recorded (a negated literal whole), in source order with the field
-- forms.
def af (sp at_ : Nat × Nat) (cast : Bool) (t : ValType) : Lower.AliasForm :=
  { span := sp, at_ := at_, cast, aliasName := "n", typ := t }
def litMsg (sp : String) : String := sp ++ ": This literal takes the type of the type alias `n` and has no single WebAssembly form: the alias stands for different types under a conditional annotation."
def castMsg (sp : String) : String := sp ++ ": This cast to the type alias `n` has no single WebAssembly form: the alias stands for different types under a conditional annotation."
#guard configurationFormError [] [af (5, 6) (4, 6) false .i64, af (5, 6) (4, 6) false .i32] == some (litMsg "4-6")
#guard configurationFormError [] [af (5, 6) (5, 6) false .i64, af (5, 6) (4, 6) false .i32] == some (litMsg "4-6")
#guard configurationFormError [] [af (5, 9) (5, 9) true .i64, af (5, 9) (5, 9) true .i32] == some (castMsg "5-9")
-- One type in every configuration, or two types under different keys: accepted.
#guard configurationFormError [] [af (5, 6) (5, 6) false .i32, af (5, 6) (5, 6) false .i32] == none
#guard configurationFormError [] [af (5, 6) (5, 6) false .i64, af (7, 8) (7, 8) false .i32] == none
-- Across kinds, the earliest in source order (as upstream sorts its report).
#guard configurationFormError [ff (9, 12) "s1" 0, ff (9, 12) "s2" 1] [af (3, 4) (3, 4) false .i64, af (3, 4) (3, 4) false .i32] ==
  some (litMsg "3-4")
#guard configurationFormError [ff (3, 5) "s1" 0, ff (3, 5) "s2" 1] [af (9, 10) (9, 10) false .i64, af (9, 10) (9, 10) false .i32] ==
  some (formMsg "3-5")

-- The aliases defined under a conditional annotation, at any depth; a top-level alias is
-- not one.
#guard (match frontEndString {} ("type t = i32;\n#[if(p)] { type n = i64; #[if(q)] { type m = f32; } }\n" ++
    "#[else] { type n = i32; }\n") with
  | .ok m => conditionalAliasNames m == ["n", "m", "n"]
  | .error _ => false)

-- Sources, with `wax` v0.3.0's verdicts (`stitch.py` pins upstream's `type-alias.t`
-- fixtures): a literal and a field access in one module, reported in source order;
def aliasTypes : String := "#[if(p)] { type n = i64; }\n#[else] { type n = i32; }\n"
#guard formVerdict (aliasTypes ++ "fn early() { _: n = 1; }\n" ++ formTypes ++ "fn get() -> i32 { return make().f; }\n") ==
  some (litMsg "73-74")
-- a cast to the alias of a value already of the alias's type is the identity, not a form
-- (upstream accepts it; here the combined lowering is still unsupported, as before);
#guard match compileWat {} .wax ("#[if(p)] { type r = &?extern; }\n#[else] { type r = &?any; }\n" ++
    "fn f(x: r) { let v = x as r; }\n").toUTF8 with
  | .error (.unsupported "module" _) => true
  | _ => false
-- A negated literal is one form, keyed by the literal and reported whole (both ends): in
-- `type n = i64; fn f() { _: n = -1; }` with `n` taken as conditional, `-1` is bytes
-- 30-32 and `1` is 31-32. Likewise in a global initializer (bytes 27-29), collected once
-- although the first lowering pass types it too.
def aliasFormsOf (src : String) : Option (List Lower.AliasForm) := do
  let m ← (frontEndString {} src).toOption
  let (_, _, _, _, as) ← (Lower.lowerModuleAll m { collectForms := true, conditionalAliases := ["n"] }).toOption
  pure as
#guard aliasFormsOf "type n = i64; fn f() { _: n = -1; }\n" ==
  some [{ span := (31, 32), at_ := (30, 32), cast := false, aliasName := "n", typ := .i64 }]
#guard aliasFormsOf "type n = i64; const g: n = -1;\n" ==
  some [{ span := (28, 29), at_ := (27, 29), cast := false, aliasName := "n", typ := .i64 }]
-- Global initializers, with `wax` v0.3.0's verdicts and positions (3:14, 3:12, 3:14,
-- 3:14): a `const` and a `let` global, a negated literal (reported whole, `-1`), `null`;
-- an alias that is `i32` in both branches is accepted.
#guard formVerdict (aliasTypes ++ "const g: n = 1;\n") == some (litMsg "66-67")
#guard formVerdict (aliasTypes ++ "let g: n = 1;\n") == some (litMsg "64-65")
#guard formVerdict (aliasTypes ++ "const g: n = -1;\n") == some (litMsg "66-68")
#guard formVerdict ("#[if(p)] { type n = &?eq; }\n#[else] { type n = &?extern; }\nconst g: n = null;\n") ==
  some (litMsg "72-76")
#guard formVerdict ("#[if(p)] { type n = i32; }\n#[else] { type n = i32; }\nconst g: n = 1;\n") == some "accept"
-- an alias defined under a conditional but used by no literal or cast: accepted.
#guard formVerdict (aliasTypes ++ "fn f() -> i32 { return 1; }\n") == some "accept"

-- Synthesized function types and `rec` groups (`Lower.Reuse`): upstream reuses the last
-- matching member of a `rec` group of several types and then rejects the module ("Type
-- mismatch: … but type '(ref $b)' is expected"); here it is unsupported in every mode,
-- naming the member upstream would reuse. A function with a parameter reuses nothing.
def recReuse (members : String) (sig : String := "") : String :=
  s!"rec \{ {members} }\nfn get({sig}) -> i32 \{ 1; }\nconst f = get;\n"
def recMsg (b : String) : String :=
  s!"not lowered yet: a function's synthesized type would reuse `{b}`, a member of a rec group; upstream reuses it and rejects the module (module lane)"
#guard [Wat.Mode.wax, .plain].all fun mode =>
  match compileWat {} mode (recReuse "type a = fn() -> i32; type b = fn() -> i32;").toUTF8 with
  | .error (.unsupported "module" m) => m == recMsg "b"
  | _ => false
#guard match compile {} (recReuse "type a = fn() -> i32; type b = fn() -> i32;").toUTF8 with
  | .error (.unsupported "module" m) => m == recMsg "b"
  | _ => false
#guard match compileWat {} .wax (recReuse "type a = fn() -> i32; type b = fn() -> i64;").toUTF8 with
  | .error (.unsupported "module" m) => m == recMsg "a"
  | _ => false
#guard (compileWat {} .wax (recReuse "type a = fn() -> i32; type b = fn() -> i32;" "x: i32").toUTF8).toOption.map
  (·.splitOn "(type $<func:get> (func (param $x i32) (result i32)))" |>.length) == some 2

-- Same-name functions in disjoint branches under string conditions (no owner plan): the
-- heuristic lowering is unchanged by `Lower.Reuse.visibleSigs` (owner scopes only), so
-- these stay unsupported, as before, where upstream accepts.
#guard ["#[if(t = \"a\")] { import \"m\" { fn get() -> i32; } const f = get; }\n",
        "#[if(t = \"a\")] { fn get() -> i32 { 1; } const f = get; }\n"].all fun arm =>
  match compileWat {} .wax ("type ti = fn() -> i32;\ntype tl = fn() -> i64;\n" ++ arm ++
      "#[else] { fn get() -> i64 { 2; } const f = get; }\n").toUTF8 with
  | .error (.unsupported "module" m) => m == "the combined output is invalid in a configuration (in a configuration of the conditionals: type mismatch) after each configuration type-checked on its own, owner-run selection is not implemented, so this is not decided (module lane)"
  | _ => false

-- A named type in one arm and an inline signature in the other, under a string condition
-- (no owner plan): the module's function table is unchanged (`FieldCtx.cfgOf` applies
-- with owner scopes only), so this stays unsupported, as before.
#guard match compileWat {} .wax ("type ti = fn() -> i32;\ntype tl = fn() -> i64;\n" ++
    "#[if(t = \"a\")] { fn get: ti { 1; } const f = get; }\n#[else] { fn get() -> i64 { 2; } const f = get; }\n").toUTF8 with
  | .error (.unsupported "module" m) => m == "the combined output is invalid in a configuration (in a configuration of the conditionals: type mismatch) after each configuration type-checked on its own, owner-run selection is not implemented, so this is not decided (module lane)"
  | _ => false

-- A statement-level call through a per-arm global under a string condition (no owner
-- plan): no side remap applies (`TypeInfo.sideRemap` is set with owner scopes only), so
-- this stays unsupported with the heuristic path's reason, as before.
#guard match compileWat {} .wax ("type ti = fn() -> i32;\ntype tl = fn() -> i64;\n" ++
    "#[if(t = \"a\")] { fn get: ti { 1; } const g = get; }\n#[else] { fn get() -> i64 { 2; } const g = get; }\n" ++
    "fn h() { #[if(t = \"a\")] { _ = g() + 1; } #[else] { _ = g() + 2; } }\n").toUTF8 with
  | .error (.unsupported "module" m) => m == "the combined output is invalid in a configuration (in a configuration of the conditionals: type mismatch) after each configuration type-checked on its own, owner-run selection is not implemented, so this is not decided (module lane)"
  | _ => false

/-! ### Start functions (`start_function_signature`)

A `#[start]` function, defined or imported (single or in a group), must have no parameters
and no results, its signature being the inline one or the referenced function type
(`Lower.Check.startArity`). Each case was compared with `wax` v0.3.0 in all three modes:
`-f wasm` (full binary, `name` section included), `-f wat --unfold` (`Wat.Mode.wax`) and
`-f wat --desugar` (`Wat.Mode.plain`). Before this rule covered imports and type references,
`-f wasm` refused these modules only at the target validator, and both WAT modes printed
them. -/

def startMsg : String := "The start function must have no parameters and no results"

/-- Accepted: the reference's binary, and its WAT text (identical in both modes here). -/
def startAccepted : List (String × String × String) := [
  ("import \"m\" #[start] fn f();\n",
   "0061736d01000000010401600000020701016d01660000080100000b046e616d65010401000166",
   "(import \"m\" \"f\" (func $f))\n(start $f)\n"),
  ("type t = fn();\nimport \"m\" #[start] fn f: t;\n",
   "0061736d01000000010401600000020701016d016600000801000011046e616d65010401000166040401000174",
   "(type $t (func))\n(import \"m\" \"f\" (func $f (type $t)))\n(start $f)\n"),
  ("type t = fn();\n#[start] fn f: t {}\n",
   "0061736d01000000010401600000030201000801000a040102000b0011046e616d65010401000166040401000174",
   "(type $t (func))\n(func $f (type $t))\n(start $f)\n"),
  ("import \"m\" { #[start] fn f(); fn g(i32); }\n",
   "0061736d0100000001080260000060017f00020d02016d01660000016d01670001080100000e046e616d65010702000166010167",
   "(import \"m\" \"f\" (func $f))\n(import \"m\" \"g\" (func $g (param i32)))\n(start $f)\n"),
  ("rec { type t = fn(i32); type u = fn(); }\nimport \"m\" #[start] fn f: u;\n",
   "0061736d01000000010a014e0260017f00600000020701016d016600010801000014046e616d65010401000166040702000174010175",
   "(rec (type $t (func (param i32))) (type $u (func)))\n(import \"m\" \"f\" (func $f (type $u)))\n(start $f)\n")]
#guard startAccepted.all fun (src, bin, wat) =>
  (compile {} src.toUTF8).toOption.map hex == some bin &&
  (compileWat {} .wax src.toUTF8).toOption == some wat &&
  (compileWat {} .plain src.toUTF8).toOption == some wat

/-- Rejected by the reference with "The start function must have no parameters and no
results.": imported with a parameter or a result, through a value-type alias, in an import
group, through a type reference (also inside a `rec` group, and with a matching inline
signature), and a defined function through a type reference. -/
def startRejected : List String := [
  "import \"m\" #[start] fn f(i32);\n",
  "import \"m\" #[start] fn f() -> i32;\n",
  "type w = i32;\nimport \"m\" #[start] fn f(w);\n",
  "import \"m\" { fn g(); #[start] fn f(i64); }\n",
  "type t = fn(i32);\nimport \"m\" #[start] fn f: t;\n",
  "rec { type t = fn(i32); type u = fn(); }\nimport \"m\" #[start] fn f: t;\n",
  "type t = fn(i32);\nimport \"m\" #[start] fn f: t (i32);\n",
  "type t = fn(i32);\n#[start] fn f: t {}\n",
  "type t = fn() -> i32;\n#[start] fn f: t { 1 }\n",
  "#[start] fn f(x: i32) {}\n",
  -- An inline signature that agrees with its type reference only once the alias is expanded
  -- (defined and imported), and a named reference type spelled at another location.
  "type w = i32;\ntype t = fn(i32);\n#[start] fn f: t (x: w) {}\n",
  "type w = i32;\ntype t = fn(i32);\nimport \"m\" #[start] fn f: t (w);\n",
  "type u = {x: i32};\ntype t = fn(&u);\n#[start] fn f: t (p: &u) {}\n"]
def isStartError {α : Type} : Except Error α → Bool
  | .error (.typing m) => m == startMsg
  | _ => false
#guard startRejected.all fun src =>
  isStartError (compile {} src.toUTF8) && isStartError (compileWat {} .wax src.toUTF8) &&
  isStartError (compileWat {} .plain src.toUTF8)

/-- Rejected by the reference with another diagnostic first, and here with the start one: a
non-nullary inline signature beside a mismatched, unbound or non-function type reference
(defined and imported). The reference reports "The inline function type does not match the
type definition.", "The type 'nope' is not bound." or "Expected function type.". The
lowering takes the inline signature without looking the reference up, so the start rule is
what rejects these in WAT; the verdict is the reference's in every mode (it was before this
rule covered type references, for the defined ones). -/
def startRejectedFirstByOther : List String := [
  "type t = fn(i32);\n#[start] fn f: t (x: f64) {}\n",
  "type t = fn();\n#[start] fn f: t (x: i32) {}\n",
  "#[start] fn f: nope (x: i32) {}\n",
  "type s = { x: i32 };\n#[start] fn f: s (x: i32) {}\n",
  "type t = fn(i32);\nimport \"m\" #[start] fn f: t (f64);\n",
  "import \"m\" #[start] fn f: nope (i32);\n"]
#guard startRejectedFirstByOther.all fun src =>
  isStartError (compile {} src.toUTF8) && isStartError (compileWat {} .wax src.toUTF8) &&
  isStartError (compileWat {} .plain src.toUTF8)

/-- **Known gap, not a start-rule case:** a nullary inline signature beside a non-nullary
type reference. The reference rejects it ("The inline function type does not match the type
definition."); here only the resolver compares the two, so binary refuses it and both WAT
modes print it, as for any inline signature mismatch (`wax-fn-type-ref.t/inline-bad`).
Pinned so that a fix shows up here. -/
def inlineMismatchNullary : List String := [
  "type t = fn(i32);\n#[start] fn f: t () {}\n",
  "type t = fn(i32);\nimport \"m\" #[start] fn f: t ();\n"]
#guard inlineMismatchNullary.all fun src =>
  (match compile {} src.toUTF8 with
    | .error (.resolve m) => m == "inline signature does not match type 0"
    | _ => false) &&
  (compileWat {} .wax src.toUTF8).toOption.isSome && (compileWat {} .plain src.toUTF8).toOption.isSome

-- Without an inline signature, a missing or non-function type reference keeps its own
-- diagnostic, as the reference reports it ("The type 'nope' is not bound.", "Expected
-- function type.").
#guard ["import \"m\" #[start] fn f: nope;\n", "type s = { x: i32 };\nimport \"m\" #[start] fn f: s;\n"].all
  fun src => [compile {} src.toUTF8 |>.map (fun _ => ()),
      compileWat {} .wax src.toUTF8 |>.map (fun _ => ()),
      compileWat {} .plain src.toUTF8 |>.map (fun _ => ())].all fun r =>
    !isStartError r && r.toOption.isNone
-- Generated type declarations in the owner-run parity (`Provenance.checkGenerated`), by
-- path: the union of the runs' references, in hash order, is checked (no-reuse replay,
-- nested order, a top-level alias); a definition referring to a type declared per arm
-- is not checked (`.error`: the isolated guard decides, as before).
def genNoReuse : String := "type ti = fn() -> i32;\n#[if(p)] { fn get: ti { 1; } const g = get; }\n#[else] { fn get() -> i64 { 2; } const g = get; }\nfn h() { #[if(p)] { _ = g() + 1; } #[else] { _ = g() + 2; } }\n"
def genOrder : String := "fn a(x: i32) -> i32 { x; }\nfn b(x: i64) -> i64 { x; }\nfn c(x: f32) -> f32 { x; }\nfn d(x: f64) -> f64 { x; }\nfn e(x: i32, y: i32) -> i32 { x; }\nconst gb = b;\nconst gd = d;\n#[if(p)] {\n  const ga = a;\n  #[if(q)] { fn u1() -> i64 { return gb(1); } const gc = c; }\n  #[else] { fn u2() -> f64 { return gd(1.0); } }\n}\n#[else] { const ge = e; }\n"
def genAlias : String := "type w = i32;\n#[if(p)] { fn mk(a: w) -> w { return a; } const g = mk; }\n#[else] { fn nk(a: i64) -> i64 { return a; } const g = nk; }\n"
def genCondRef : String := "#[if(p)] { type s = { x: i32 }; fn mk(a: i32) -> &s { return {s| x: a}; } const g = mk; }\n#[else] { type s = { x: i64 }; fn mk(a: i32) -> &s { return {s| x: 1}; } const g = mk; }\n"
-- `ord2`: functions used as values inside bodies (upstream's own resolved output lacks
-- the declarative segment, so `stitch.py` cannot normalize it; its Wax WAT tokens equal
-- upstream's).
def genOrd2 : String := "fn a(x: i32) -> i32 { x; }\nfn b(x: i64) -> i64 { x; }\nfn c(x: f32) -> f32 { x; }\nfn d(x: f64) -> f64 { x; }\nfn e(x: i32, y: i32) -> i32 { x; }\n#[if(p)] {\n  const ga = a;\n  #[if(q)] { fn u1() -> i64 { let k = b; return k(1); } const gc = c; }\n  #[else] { fn u2() -> f64 { let k = d; return k(1.0); } }\n}\n#[else] { const ge = e; fn u3() -> i32 { let k = a; return k(2); } }\n"
#guard [genNoReuse, genOrder, genAlias, genOrd2].all fun src => parityOf src == some (.ok (.ok ()))
#guard match parityOf genCondRef with
  | some (.error m) => m == "the generated type <func:mk> refers to a type whose meaning may differ between runs"
  | _ => false

-- The numeric-index guard, discriminating: the no-reuse replay's real parity input with
-- one global retyped `(ref 1)` (a numeric index, which production lowering never writes)
-- fails closed with the guard's reason, not another.
def numericRetype : Target.Text.ModuleField → Target.Text.ModuleField
  | .moduleIf c th el => .moduleIf c th (el.map (·.map fun
      | .global id g init ex => .global id { g with typ := .ref ⟨false, .type (.num 1)⟩ } init ex
      | f => f))
  | f => f
#guard (do
    let m ← (frontEndString {} genNoReuse).toOption
    let conds := openConds m
    let vars ← (conds.foldlM Conditions.scan []).toOption
    let configs ← (Conditions.configurations vars conds).toOption
    let os ← (ownerScopes? m vars configs).toOption.join
    let (t, prov, complete) ← (Lower.lowerModuleProv m { owners := some os }).toOption
    pure (ownerParity {} m os { t with fields := t.fields.map numericRetype } prov complete)) ==
  some (.error "a numeric type index appears where generated type declarations are present")
-- A generated definition referring to a top-level type redeclared in a branch (upstream:
-- "A type named 's' is already bound"; the front end accepts the redeclaration): the
-- name is not stable, so the parity fails closed (per-run validation also refuses the
-- combined output).
def genShadow : String := "type s = { x: i32 };\n#[if(p)] { type s = { x: i64 }; fn mk(a: i32) -> &s { return {s| x: 1}; } const g = mk; }\n#[else] { fn mk(a: i32) -> &s { return {s| x: a}; } const g = mk; }\n"
#guard match parityOf genShadow with
  | some (.error m) => m == "the generated type <func:mk> refers to a type whose meaning may differ between runs"
  | _ => false

-- The collision fallback, deterministic, with actual generated names: `<func:f0>` and
-- `<func:f3>` share a hash bucket, so the set check is not performed (outer `.error`), and
-- the isolated guard refuses the module (upstream's stitched output does not commute).
def genCollide : String := "#[if(p)] { fn f0(x: i32) -> i32 { x; } const g0 = f0; }\n#[else] { fn f3(x: i64) -> i64 { x; } const g3 = f3; }\n"
#guard parityOf genCollide == some (.error "two generated types share a hash bucket, so their order depends on reference order")
#guard match compileWat {} .wax genCollide.toUTF8 with
  | .error (.unsupported "module" m) => m == "the combined output, built with upstream's owner plan, could not be checked against its owner runs (two generated types share a hash bucket, so their order depends on reference order), and differs in a configuration from that configuration's own lowering, so it is not accepted (module lane)"
  | _ => false

/-! ### Type and alias names (`add_alias`, `add_type`)

Types and value-type aliases share one namespace (`Lower.Check.checkTypeNames`). Each case
was compared with `wax` v0.3.0 in all three modes (`-f wat --unfold`, `--desugar`,
`-f wasm`), with and without `-D`: the verdict and the first message agree, at the
reference's position (as byte offsets here, line:column there). -/

/-- The error of every mode: binary, Wax WAT and plain WAT. -/
def typingIn (o : Options) (src : String) : List (Option String) :=
  [compile o src.toUTF8 |>.map (fun _ => ()), compileWat o .wax src.toUTF8 |>.map (fun _ => ()),
   compileWat o .plain src.toUTF8 |>.map (fun _ => ())].map fun
    | .error (.typing m) => some m
    | _ => none

/-- Rejected by the reference with this message, at this position, in every mode. -/
def dupRejected : List (String × String) := [
  -- two types; two aliases; an alias and a type, either order (reported at the alias)
  ("type t = fn() -> i32;\ntype t = fn() -> i64;\nfn f() {}\n", "27-28: A type named 't' is already bound."),
  ("type w = i32;\ntype w = i64;\nfn f() {}\n", "19-20: A type alias named 'w' is already bound."),
  ("type w = i32;\ntype w = fn() -> i32;\nfn f() {}\n", "5-6: A type named 'w' is already bound."),
  ("type w = fn() -> i32;\ntype w = i32;\nfn f() {}\n", "27-28: A type named 'w' is already bound."),
  -- `rec` members: inside one group, against an earlier type, against a later alias
  ("rec { type a = fn(); type a = fn() -> i32; }\nfn f() {}\n", "26-27: A type named 'a' is already bound."),
  ("type a = fn();\nrec { type b = fn(); type a = fn() -> i32; }\nfn f() {}\n", "41-42: A type named 'a' is already bound."),
  ("type w = i32;\nrec { type w = fn(); }\nfn f() {}\n", "5-6: A type named 'w' is already bound."),
  -- order: aliases before types; a group's names before its signatures; reserved first
  ("type t = fn();\ntype t = fn() -> i32;\ntype w = i32;\ntype w = i64;\nfn f() {}\n",
   "56-57: A type alias named 'w' is already bound."),
  ("type t = fn();\ntype t = fn(x: i32, x: i32);\nfn f() {}\n", "20-21: A type named 't' is already bound."),
  ("rec { type a = fn(x: i32, x: i32); type a = fn(); }\nfn f() {}\n", "40-41: A type named 'a' is already bound."),
  ("type i32 = fn();\ntype i32 = fn();\nfn f() {}\n", "'i32' is a reserved built-in type name."),
  ("fn g(x: i32, x: i32) {}\ntype w = i32;\ntype w = i64;\n", "43-44: A type alias named 'w' is already bound."),
  ("fn f() { x }\ntype t = fn();\ntype t = fn() -> i32;\n", "33-34: A type named 't' is already bound.")]
#guard dupRejected.all fun (src, msg) => (typingIn {} src).all (· == some msg)

-- Under conditionals, names meet only in a configuration that selects both: rejected
-- without `-D` (every configuration is checked) and in the configurations that select both.
def shadowSrc : String := "type s = { x: i32 };\n#[if(p)] { type s = { x: i64 }; }\nfn f() {}\n"
def overlapSrc : String := "#[if(p)] { type t = fn() -> i32; }\n#[if(q)] { type t = fn() -> i64; }\nfn f() {}\n"
def dpq (p q : Bool) : Options := { defines := [("p", .bool p), ("q", .bool q)] }
#guard (typingIn {} shadowSrc).all (· == some "37-38: A type named 's' is already bound.")
#guard (typingIn { defines := [("p", .bool true)] } shadowSrc).all (· == some "37-38: A type named 's' is already bound.")
#guard (typingIn {} overlapSrc).all (· == some "51-52: A type named 't' is already bound.")
#guard (typingIn (dpq true true) overlapSrc).all (· == some "51-52: A type named 't' is already bound.")
#guard [(dpq true false), (dpq false true), (dpq false false)].all fun o =>
  (compile o overlapSrc.toUTF8).toOption.isSome && (compileWat o .plain overlapSrc.toUTF8).toOption.isSome
#guard (compile { defines := [("p", .bool false)] } shadowSrc.toUTF8).toOption.isSome

-- Disjoint arms and complementary guards may reuse a name (types, aliases, mixed):
-- accepted in Wax WAT without `-D`, and in every mode under each value of `p`.
def disjointSrcs : List String := [
  "#[if(p)] { type t = fn() -> i32; }\n#[else] { type t = fn() -> i64; }\nfn f() {}\n",
  "#[if(p)] { type w = i32; }\n#[else] { type w = i64; }\nfn f() {}\n",
  "#[if(p)] { type t = fn() -> i32; }\n#[else] { type t = i64; }\nfn f() {}\n",
  "#[if(p)] { type t = fn() -> i32; }\n#[if(not(p))] { type t = fn() -> i64; }\nfn f() {}\n"]
#guard disjointSrcs.all fun src =>
  (compileWat {} .wax src.toUTF8).toOption.isSome &&
  [true, false].all fun b =>
    let o : Options := { defines := [("p", .bool b)] }
    (compile o src.toUTF8).toOption.isSome && (compileWat o .wax src.toUTF8).toOption.isSome &&
      (compileWat o .plain src.toUTF8).toOption.isSome
-- Functions and globals are another namespace.
#guard ["type t = fn();\nfn t() {}\n", "type w = i32;\nconst w: i32 = 1;\n"].all fun src =>
  (compile {} src.toUTF8).toOption.isSome

/-! ### Statement-level `dispatch` and `match` (`toplevel_instruction`)

As a statement, upstream types the lowering of a `dispatch` or `match` as a sequence in the
current stack: the values the statements before it left are under it, the trailing arm's
holes may take them, and the values it leaves stay on the stack for what follows, the
function's result included. As an operand it is checked in isolation, and a value left at
its end is rejected. Each case was compared with `wax` v0.3.0: the full binary (`name`
section included), `-f wat --unfold` (`Wat.Mode.wax`), and `--desugar`, which reassembles
with `wasm-tools` to the same binary (the reference folds it; `Wat.Mode.plain` prints it
unfolded, as `.wax` here, there being no Wax notation). -/

/-- Accepted: the trailing arm's value as the function's result (`dispatch`, `match`), a
hole of the trailing arm taking a value from before the `dispatch`, and a value left by
the `dispatch` taken by a later statement's holes. -/
def inlineAccepted : List (String × String × String) := [
  ("#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    dispatch x [ 'a, else 'b ] {\n        'b: { }\n        'a: { 7; }\n    }\n}\n",
   "0061736d0100000001060160017f017f03020100070501016600000a120110000240024020000e0101000b0b41070b001e046e616d6501040100016602060100010001780309010002000161010162",
   "(func $f (export \"f\") (param $x i32) (result i32)\n  block $a\n    block $b\n      local.get $x\n      br_table $a $b\n    end\n  end\n  i32.const 7\n)\n"),
  ("#[export = \"f\"]\nfn f(x: &?any) -> i32 {\n    match x {\n        null => { return 1; }\n        _ => { 2; }\n    }\n}\n",
   "0061736d0100000001060160016e017f03020100070501016600000a16011400024002402000d5001a0c010b41010f0b41020b0026046e616d6501040100016602060100010001780311010002000764656661756c74010361726d",
   "(func $f (export \"f\") (param $x anyref) (result i32)\n  block $default\n    block $arm\n      local.get $x\n      br_on_null $arm\n      drop\n      br $default\n    end\n    i32.const 1\n    return\n  end\n  i32.const 2\n)\n"),
  ("#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    5;\n    dispatch x [ 'a, else 'b ] {\n        'b: { }\n        'a: { _ + 1; }\n    }\n}\n",
   "0061736d0100000001060160017f017f03020100070501016600000a1501130041050240024020000e0101000b0b41016a0b001e046e616d6501040100016602060100010001780309010002000161010162",
   "(func $f (export \"f\") (param $x i32) (result i32)\n  i32.const 5\n  block $a\n    block $b\n      local.get $x\n      br_table $a $b\n    end\n  end\n  i32.const 1\n  i32.add\n)\n"),
  ("#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    5;\n    dispatch x [ 'a, else 'b ] {\n        'b: { }\n        'a: { 6; }\n    }\n    _ * _;\n}\n",
   "0061736d0100000001060160017f017f03020100070501016600000a1501130041050240024020000e0101000b0b41066c0b001e046e616d6501040100016602060100010001780309010002000161010162",
   "(func $f (export \"f\") (param $x i32) (result i32)\n  i32.const 5\n  block $a\n    block $b\n      local.get $x\n      br_table $a $b\n    end\n  end\n  i32.const 6\n  i32.mul\n)\n"),
  -- A fresh binding in the last written dispatch arm or in a match default.
  ("fn f() -> i32 { dispatch 0 [ else 'a ] { 'a: { let y = 7; } } y }\n",
   "0061736d010000000105016000017f030201000a14011201017f024041000e00000b4107210020000b001b046e616d6501040100016602060100010001790306010001000161",
   "(func $f (result i32)\n  (local $y i32)\n  block $a\n    i32.const 0\n    br_table $a\n  end\n  i32.const 7\n  local.set $y\n  local.get $y\n)\n"),
  ("fn f(x: &?any) -> i32 { match x { _ => { let y = 7; } } y }\n",
   "0061736d0100000001060160016e017f030201000a0c010a01017f4107210120010b0016046e616d650104010001660209010002000178010179",
   "(func $f (param $x anyref) (result i32)\n  (local $y i32)\n  i32.const 7\n  local.set $y\n  local.get $y\n)\n"),
  -- A non-null local assigned in the trailing arm is initialized after the statement; a
  -- default-only match (its scrutinee typed, not emitted); a statement in a block with
  -- parameters, whose trailing arm's hole takes the block's argument.
  ("type s = { v: i32 };\n#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    let p: &s;\n    dispatch x [ 'a, else 'b ] {\n        'b: { }\n        'a: { p = {s| v: 3}; }\n    }\n    p.v\n}\n",
   "0061736d01000000010a025f017f0060017f017f03020101070501016600000a20011e010164000240024020000e0101000b0b4103fb000021012001fb0200000b002f046e616d65010401000166020901000200017801017003090100020001610101620404010001730a06010001000176",
   "(type $s (struct (field $v i32)))\n(func $f (export \"f\") (param $x i32) (result i32)\n  (local $p (ref $s))\n  block $a\n    block $b\n      local.get $x\n      br_table $a $b\n    end\n  end\n  i32.const 3\n  struct.new $s\n  local.set $p\n  local.get $p\n  struct.get $s $v\n)\n"),
  ("#[export = \"f\"]\nfn f(x: &?any) -> i32 {\n    match x { _ => { 1; } }\n}\n",
   "0061736d0100000001060160016e017f03020100070501016600000a0601040041010b0013046e616d650104010001660206010001000178",
   "(func $f (export \"f\") (param $x anyref) (result i32)\n  i32.const 1\n)\n"),
  ("#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    3;\n    do (i32) -> i32 {\n        dispatch x [ 'a, else 'b ] { 'b: { } 'a: { _ + 1; } }\n    }\n}\n",
   "0061736d0100000001060160017f017f03020100070501016600000a18011600410302000240024020000e0101000b0b41016a0b0b001e046e616d6501040100016602060100010001780309010002010161020162",
   "(func $f (export \"f\") (param $x i32) (result i32)\n  i32.const 3\n  block (param i32) (result i32)\n    block $a\n      block $b\n        local.get $x\n        br_table $a $b\n      end\n    end\n    i32.const 1\n    i32.add\n  end\n)\n")]
#guard inlineAccepted.all fun (src, bin, wat) =>
  (compile {} src.toUTF8).toOption.map hex == some bin &&
  (compileWat {} .wax src.toUTF8).toOption == some wat &&
  (compileWat {} .plain src.toUTF8).toOption == some wat

/-- A trailing binding stops at an enclosing block or operand boundary. A non-null
declaration in the enclosing scope still needs an assignment there. Check the typing
error in each mode so an unbound name cannot pass for an uninitialized local. -/
def inlineScopeRejected : List (String × String) := [
  ("fn f(r: &?any) -> i32 { match r { null => { dispatch 0 [ else 'a ] { 'a: { let y = 7; } } return y; } _ => {} } y }",
   "unbound variable `y`"),
  ("fn f() -> i32 { return (dispatch 0 [ else 'a ] { 'a: { let y = 7; } }, y); }",
   "unbound variable `y`"),
  ("fn f(r: &?any) -> i32 { return (match r { _ => { let y = 7; } }, y); }",
   "unbound variable `y`"),
  ("fn f(r: &any) -> &any { match r { _ => { let y: &any; do { y = r; } } } y }",
   "The local variable 'y' has not been initialized.")]
#guard inlineScopeRejected.all fun (src, msg) =>
  (typingIn {} src).all fun err => err.any (·.endsWith msg)

/-- Rejected by the reference with "This value remains on the stack.": a `dispatch` or
`match` leaving a value as an operand (a `let` initializer, an operator's operand, a
`dispatch` index). -/
def inlineRejected : List String := [
  "#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    let y: i32 = dispatch x [ 'a, else 'b ] { 'b: { } 'a: { 7; } };\n    y\n}\n",
  "#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    let y = dispatch x [ 'a, else 'b ] { 'b: { } 'a: { 7; } };\n    y\n}\n",
  "#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    1 + dispatch x [ 'a, else 'b ] { 'b: { } 'a: { 7; } }\n}\n",
  "#[export = \"f\"]\nfn f(x: &?any) -> i32 {\n    let y = match x { null => { return 1; } _ => { 2; } };\n    y\n}\n",
  "#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    dispatch (dispatch x [ 'c, else 'd ] { 'd: { } 'c: { 1; } }) [ 'a, else 'b ] {\n        'b: { }\n        'a: { 7; }\n    }\n}\n"]
#guard inlineRejected.all fun src =>
  [compile {} src.toUTF8 |>.map (fun _ => ()), compileWat {} .wax src.toUTF8 |>.map (fun _ => ()),
   compileWat {} .plain src.toUTF8 |>.map (fun _ => ())].all fun
    | .error (.typing m) => m.endsWith "This value remains on the stack."
    | _ => false

/-- Rejected by the reference ("An expression is expected here. This instruction returns 0
values."): a default-only `match` whose scrutinee is a `dispatch` leaving no value, as a
statement with a trailing value and with a diverging default. Upstream types such a
scrutinee on its own (`match_recover_scrutinee`); here it is checked before the statement
takes the stack, so the trailing value does not make it acceptable. -/
def matchScrutineeRejected : List String := [
  "#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    match (dispatch x [ 'a, else 'b ] { 'b: { } 'a: { } }) { _ => { 1; } }\n}\n",
  "#[export = \"f\"]\nfn f(x: i32) -> i32 {\n    match (dispatch x [ 'a, else 'b ] { 'b: { } 'a: { } }) { _ => { return 1; } }\n}\n"]
#guard matchScrutineeRejected.all fun src =>
  [compile {} src.toUTF8 |>.map (fun _ => ()), compileWat {} .wax src.toUTF8 |>.map (fun _ => ()),
   compileWat {} .plain src.toUTF8 |>.map (fun _ => ())].all fun
    | .error (.typing _) => true
    | _ => false

/-! ### Call operands typed first, emitted last (`type_trailing_operand`)

A `call_ref` callee is typed before the arguments, for its function type, but emitted after
them. So a callee may read a local an argument initializes (`k((k := g))`), and the
callee's own writes are not visible to the arguments. Compared with `wax` v0.3.0: the full
binary (`name` section included) and `-f wat --unfold` (both WAT modes here). -/

/-- Accepted:
* a continuation receiver or bind source reading a local initialized by an earlier operand;
* a callee reading the local its argument initializes;
* the nested call `k(g)(k := g)`;
* a callee that calls a function on it, emitted once;
* the initialization in the second argument;
* a struct-field callee. -/
def trailingAccepted : List (String × String × String) := [
  ("type ft = fn(&cont);\ntype ct = cont ft;\ntype ft0 = fn();\ntype ct0 = cont ft0;\nfn f(g: &ct) -> &ct0 { let k: &ct; ct0::bind(k := g, k) }\n",
   "0061736d0100000001140560016468005d006000005d0260016401016403030201040a10010e01016401200022012001e101030b002b046e616d65010401000166020901000200016701016b041304000266740102637402036674300303637430",
   "(type $ft (func (param (ref cont))))\n(type $ct (cont $ft))\n(type $ft0 (func))\n(type $ct0 (cont $ft0))\n(func $f (param $g (ref $ct)) (result (ref $ct0))\n  (local $k (ref $ct))\n  local.get $g\n  local.tee $k\n  local.get $k\n  cont.bind $ct $ct0\n)\n"),
  ("type ft = fn(&cont);\ntype ct = cont ft;\nfn f(g: &ct) { let k: &ct; k.resume(k := g); }\n",
   "0061736d01000000010d0360016468005d006001640100030201020a10010e01016401200022012001e301000b0021046e616d65010401000166020901000200016701016b0409020002667401026374",
   "(type $ft (func (param (ref cont))))\n(type $ct (cont $ft))\n(func $f (param $g (ref $ct))\n  (local $k (ref $ct))\n  local.get $g\n  local.tee $k\n  local.get $k\n  resume $ct\n)\n"),
  ("type FT = fn(&FT);\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    k((k := g));\n}\n",
   "0061736d01000000010601600164000003020100070501016600000a0f010d0101640020002201200114000b001d046e616d65010401000166020901000200016701016b04050100024654",
   "(type $FT (func (param (ref $FT))))\n(func $f (export \"f\") (param $g (ref $FT))\n  (local $k (ref $FT))\n  local.get $g\n  local.tee $k\n  local.get $k\n  call_ref $FT\n)\n"),
  ("type FT = fn(&FT) -> &FT;\n#[export = \"f\"]\nfn f(g: &FT) -> &FT {\n    let k: &FT;\n    return k(g)(k := g);\n}\n",
   "0061736d010000000108016001640001640003020100070501016600000a140112010164002000220120002001140014000f0b001d046e616d65010401000166020901000200016701016b04050100024654",
   "(type $FT (func (param (ref $FT)) (result (ref $FT))))\n(func $f (export \"f\") (param $g (ref $FT)) (result (ref $FT))\n  (local $k (ref $FT))\n  local.get $g\n  local.tee $k\n  local.get $g\n  local.get $k\n  call_ref $FT\n  call_ref $FT\n  return\n)\n"),
  ("type FT = fn(&FT) -> &FT;\nfn pick(x: &FT) -> &FT { x }\n#[export = \"f\"]\nfn f(g: &FT) -> &FT {\n    let k: &FT;\n    pick(k)((k := g));\n}\n",
   "0061736d01000000010801600164000164000303020000070501016600010a1602040020000b0f01016400200022012001100014000b0028046e616d65010a0200047069636b010166020e020001000178010200016701016b04050100024654",
   "(type $FT (func (param (ref $FT)) (result (ref $FT))))\n(func $pick (param $x (ref $FT)) (result (ref $FT))\n  local.get $x\n)\n(func $f (export \"f\") (param $g (ref $FT)) (result (ref $FT))\n  (local $k (ref $FT))\n  local.get $g\n  local.tee $k\n  local.get $k\n  call $pick\n  call_ref $FT\n)\n"),
  ("type FT = fn(&FT, &FT);\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    k(g, (k := g));\n}\n",
   "0061736d01000000010d0260026400640000600164000003020101070501016600000a11010f01016400200020002201200114000b001d046e616d65010401000166020901000200016701016b04050100024654",
   "(type $FT (func (param (ref $FT) (ref $FT))))\n(func $f (export \"f\") (param $g (ref $FT))\n  (local $k (ref $FT))\n  local.get $g\n  local.get $g\n  local.tee $k\n  local.get $k\n  call_ref $FT\n)\n"),
  ("type FT = fn(&FT);\ntype clo = { func: &FT };\n#[export = \"f\"]\nfn f(g: &FT) {\n    let c: &clo;\n    c.func((c := {clo| func: g}).func);\n}\n",
   "0061736d01000000010b0260016400005f0164000003020100070501016600000a1a0118010164012000fb00012201fb0201002001fb02010014000b002d046e616d650104010001660209010002000167010163040a02000246540103636c6f0a09010101000466756e63",
   "(type $FT (func (param (ref $FT))))\n(type $clo (struct (field $func (ref $FT))))\n(func $f (export \"f\") (param $g (ref $FT))\n  (local $c (ref $clo))\n  local.get $g\n  struct.new $clo\n  local.tee $c\n  struct.get $clo $func\n  local.get $c\n  struct.get $clo $func\n  call_ref $FT\n)\n")]
#guard trailingAccepted.all fun (src, bin, wat) =>
  (compile {} src.toUTF8).toOption.map hex == some bin &&
  (compileWat {} .wax src.toUTF8).toOption == some wat &&
  (compileWat {} .plain src.toUTF8).toOption == some wat

/-- Rejected by the reference ("The local variable 'k' has not been initialized."):
* a value that would need a write from the continuation receiver or bind source;
* the callee's write seen by an argument (`(k := g)(k)`);
* the same through a nested call;
* an argument read before a later argument's write;
* a read nothing initializes. -/
def trailingRejected : List String := [
  "type ft = fn(&cont);\ntype ct = cont ft;\ntype ft0 = fn();\ntype ct0 = cont ft0;\nfn f(g: &ct) -> &ct0 { let k: &ct; ct0::bind(k, k := g) }\n",
  "type ft = fn(&cont);\ntype ct = cont ft;\nfn f(g: &ct) { let k: &ct; (k := g).resume(k); }\n",
  "type ft = fn(&cont);\ntype ct = cont ft;\ntag err(&cont);\ntag hop();\nfn f(g: &ct) { let k: &ct; (k := g).resume_throw(err(k)) on [hop -> switch]; }\n",
  "type ft = fn(&cont);\ntype ct = cont ft;\nfn ex(v: &cont) -> &?exn { null }\nfn f(g: &ct) { let k: &ct; (k := g).resume_throw_ref(ex(k)); }\n",
  "type back_ft = fn();\ntype back_ct = cont back_ft;\ntype ft = fn(&cont, &?back_ct);\ntype ct = cont ft;\ntag hop();\nfn f(g: &ct) { let k: &ct; (k := g).switch(k, tag: hop); }\n",
  "type FT = fn(&FT);\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    (k := g)(k);\n}\n",
  "type FT = fn(&FT) -> &FT;\nfn pick(x: &FT) -> &FT { x }\n#[export = \"f\"]\nfn f(g: &FT) -> &FT {\n    let k: &FT;\n    pick((k := g))(k);\n}\n",
  "type FT = fn(&FT, &FT);\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    k(k, (k := g));\n}\n",
  "type FT = fn(&FT);\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    k(g);\n}\n"]
#guard trailingRejected.all fun src =>
  [compile {} src.toUTF8 |>.map (fun _ => ()), compileWat {} .wax src.toUTF8 |>.map (fun _ => ()),
   compileWat {} .plain src.toUTF8 |>.map (fun _ => ())].all fun
    | .error (.typing m) => m.endsWith "The local variable 'k' has not been initialized."
    | _ => false

/-- The `call_indirect` table index is typed first too (for the table access), and emitted
after the arguments: it may read a local an argument initializes (named and cast form),
and its own write is not visible to the arguments. -/
def trailingIndexAccepted : List (String × String × String) := [
  ("type FT = fn(&FT);\nfn h: FT (x: &FT) {}\ntable t: &?FT [1];\nelem e: &?FT @ t[0] = [h];\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    t[k is &FT]((k := g));\n}\n",
   "0061736d01000000010601600164000003030200000405016300000107050101660001090c01060041000b630001d2000b0a160202000b1101016400200022012001fb14001100000b0031046e616d65010702000168010166020e020001000178010200016701016b04050100024654050401000174080401000165",
   "(type $FT (func (param (ref $FT))))\n(func $h (type $FT) (param $x (ref $FT)))\n(table $t 1 (ref null $FT))\n(elem $e (table $t) (i32.const 0) (ref null $FT) (item ref.func $h))\n(func $f (export \"f\") (param $g (ref $FT))\n  (local $k (ref $FT))\n  local.get $g\n  local.tee $k\n  local.get $k\n  ref.test (ref $FT)\n  call_indirect $t (type $FT)\n)\n"),
  ("type FT = fn(&FT);\nfn h: FT (x: &FT) {}\ntable t: &?FT [1];\nelem e: &?FT @ t[0] = [h];\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    (t[k is &FT] as &FT)((k := g));\n}\n",
   "0061736d01000000010601600164000003030200000405016300000107050101660001090c01060041000b630001d2000b0a160202000b1101016400200022012001fb14001100000b0031046e616d65010702000168010166020e020001000178010200016701016b04050100024654050401000174080401000165",
   "(type $FT (func (param (ref $FT))))\n(func $h (type $FT) (param $x (ref $FT)))\n(table $t 1 (ref null $FT))\n(elem $e (table $t) (i32.const 0) (ref null $FT) (item ref.func $h))\n(func $f (export \"f\") (param $g (ref $FT))\n  (local $k (ref $FT))\n  local.get $g\n  local.tee $k\n  local.get $k\n  ref.test (ref $FT)\n  call_indirect $t (type $FT)\n)\n")]
#guard trailingIndexAccepted.all fun (src, bin, wat) =>
  (compile {} src.toUTF8).toOption.map hex == some bin &&
  (compileWat {} .wax src.toUTF8).toOption == some wat &&
  (compileWat {} .plain src.toUTF8).toOption == some wat
#guard [compile {} "type FT = fn(&FT);\nfn h: FT (x: &FT) {}\ntable t: &?FT [1];\nelem e: &?FT @ t[0] = [h];\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    t[(k := g) is &FT](k);\n}\n".toUTF8 |>.map (fun _ => ()),
    compileWat {} .wax "type FT = fn(&FT);\nfn h: FT (x: &FT) {}\ntable t: &?FT [1];\nelem e: &?FT @ t[0] = [h];\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    t[(k := g) is &FT](k);\n}\n".toUTF8 |>.map (fun _ => ()),
    compileWat {} .plain "type FT = fn(&FT);\nfn h: FT (x: &FT) {}\ntable t: &?FT [1];\nelem e: &?FT @ t[0] = [h];\n#[export = \"f\"]\nfn f(g: &FT) {\n    let k: &FT;\n    t[(k := g) is &FT](k);\n}\n".toUTF8 |>.map (fun _ => ())].all fun
  | .error (.typing m) => m.endsWith "The local variable 'k' has not been initialized."
  | _ => false

/-- The descriptor fixes the field types. Wasm pushes the fields before the descriptor. -/
def descInitSrc (allocation : String) : String :=
  "rec {\n    type o = descriptor od { x: &od };\n    type od = describes o {};\n}\n" ++
  "fn f(g: &!od) -> &o { let k: &!od; " ++ allocation ++ " }\n"

-- wax v0.3.0 with `-X custom-descriptors`, including the name section and both unfolded texts.
#guard
  let src := (descInitSrc "{descriptor(k) | x: k := g}").toUTF8
  let wat := "(rec\n  (type $o (descriptor $od) (struct (field $x (ref $od))))\n" ++
    "  (type $od (describes $o) (struct))\n)\n" ++
    "(func $f (param $g (ref (exact $od))) (result (ref $o))\n" ++
    "  (local $k (ref (exact $od)))\n  local.get $g\n  local.tee $k\n  local.get $k\n  struct.new_desc $o\n)\n"
  (compile cdOpts src).toOption.map hex == some
    "0061736d010000000116024e024d015f016401004c005f006001646201016400030201020a11010f0101646201200022012001fb20000b0028046e616d65010401000166020901000200016701016b04080200016f01026f640a06010001000178" &&
  (compileWat cdOpts .wax src).toOption == some wat &&
  (compileWat cdOpts .plain src).toOption == some wat

-- A descriptor tee cannot initialize the earlier field read. Reject there in every mode.
#guard (typingIn cdOpts (descInitSrc "{descriptor(k := g) | x: k}")).all
  (· == some "137-138: The local variable 'k' has not been initialized.")

/-- The first test refines the fall-through to non-null during typing. WAX v0.3.0
still uses the nullable scrutinee for the next generated cast's source immediate. -/
def nullThenCast (scrutinee target : String) : String :=
  "#[export = \"f\"]\nfn f(v: " ++ scrutinee ++ ") -> i32 {\n    match v {\n" ++
  "        null => { return 0; }\n        " ++ target ++ " => { return 1; }\n" ++
  "        _ => { return 2; }\n    }\n}\n"

-- At byte 0x2d, flag 01 in `fb 18 01 01 6e 6c` means only the source admits null.
#guard
  let src := nullThenCast "&?any" "&i31"
  let wat := "(func $f (export \"f\") (param $v anyref) (result i32)\n" ++
    "  block $default\n    block $arm_1 (result (ref i31))\n      block $arm\n" ++
    "        local.get $v\n        br_on_null $arm\n        br_on_cast $arm_1 anyref (ref i31)\n" ++
    "        drop\n        br $default\n      end\n      i32.const 0\n      return\n    end\n" ++
    "    drop\n    i32.const 1\n    return\n  end\n  i32.const 2\n  return\n)\n"
  run src == "0061736d0100000001060160016e017f03020100070501016600000a25012300024002646c02402000d500fb1801016e6c1a0c020b41000f0b1a41010f0b41020f0b002d046e616d6501040100016602060100010001760318010003000764656661756c74010561726d5f31020361726d" &&
  (compileWat {} .wax src.toUTF8).toOption == some wat &&
  (compileWat {} .plain src.toUTF8).toOption == some wat

-- An explicit null branch inside the scrutinee still refines its result to non-null.
#guard
  let src := "fn f(v: &?any) -> i32 { 'nil: do { match (br_on_null 'nil v) { " ++
    "null => { return 0; } &i31 => { return 1; } _ => { return 2; } } } 3 }"
  (compile {} src.toUTF8).toOption.isSome &&
  [Wat.Mode.wax, .plain].all fun mode =>
    (compileWat {} mode src.toUTF8).toOption.any (·.contains "br_on_cast $arm_1 (ref any) (ref i31)")

-- A later cast cannot widen the recovered source. Check both nullability and heap type.
#guard [nullThenCast "&any" "&?i31", nullThenCast "&?struct" "&i31"].all fun src =>
  (typingIn {} src).all fun e => e.any (·.endsWith "the first type must be a supertype of the second one.")

-- With custom descriptors enabled, both casts are within one heap hierarchy.
#guard [(nullThenCast "&any" "&?i31", "(ref any) i31ref"),
        (nullThenCast "&?struct" "&i31", "structref (ref i31)")].all fun (src, types) =>
  (compile cdOpts src.toUTF8).toOption.isSome &&
  [Wat.Mode.wax, .plain].all fun mode =>
    (compileWat cdOpts mode src.toUTF8).toOption.any (·.contains ("br_on_cast $arm_1 " ++ types))

-- A bottom source falls back to the target heap. The next cast must admit that residual.
#guard (typingIn {} ("fn f() -> i32 { match null { null => { return 0; } " ++
  "&i31 => { return 1; } &struct => { return 2; } _ => { return 3; } } }")).all
    fun e => e.any (·.endsWith "incompatible match cast operand")

-- A polymorphic scrutinee survives the first cast. Each generated source
-- falls back to its own target, even with a null test between the casts.
#guard
  let src := "fn f() -> i32 { match null! { &?i31 => { return 0; } null => { return 1; } " ++
    "&eq => { return 2; } _ => { return 3; } } }"
  [{}, cdOpts].all fun opts =>
    (compile opts src.toUTF8).toOption.any (fun b => (hex b).contains "fb1800026d6d") &&
    [Wat.Mode.wax, .plain].all fun mode =>
      (compileWat opts mode src.toUTF8).toOption.any fun w =>
        w.contains "br_on_cast $arm i31ref i31ref" && w.contains "br_on_cast $arm_2 (ref eq) (ref eq)"

end Silmaril.Wasm.Wax.Full.Pipeline.Tests
