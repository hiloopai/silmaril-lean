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
-- An alias standing for different types under a literal of that alias: the same gap.
#guard undecided "function 0: type mismatch" (compileWat {} .wax
    "#[if(p)]\n{ type word = i64; }\n#[else]\n{ type word = i32; }\nfn f(n: word) -> word { n + 1; }\n".toUTF8)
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
-- A reordered field order (an import after a definition, moved first) leaves the
-- provenance incomplete (`cond/owner/reorder.wax`), with the owner plan.
#guard (provOf nestedReorder none).map (·.2) == some false
-- Without owner scopes nothing reads the provenance: its per-field pieces and the reorder
-- test are skipped, and it is reported incomplete, even where the owner-mode provenance
-- is complete (`provOf primaryThen none` above).
#guard match frontEndString {} primaryThen with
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

end Silmaril.Wasm.Wax.Full.Pipeline.Tests
