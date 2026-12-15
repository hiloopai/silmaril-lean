module

public import Silmaril.Wasm.Wax.Full.Quote.Elab
public import Silmaril.Wasm.Wat.Quote.Elab
public import Silmaril.Wasm.Wat
meta import Silmaril.Wasm.Wax.Full.Fragment.Defs
meta import Silmaril.Wasm.Binaryen.Exe.CoreInputCheck
meta import Silmaril.Wasm.Validation.Check.Validate

/-! Cross-language quotation and runtime regressions. -/

namespace Silmaril.Wasm.Wax.Full.Quote.Tests

public abbrev Tree := Full.Module Loc

-- Same input, two targets, including a reducible alias.
def tree : Tree := wax% "fn f() -> i32 { 1; }"
def core : Wasm.Module := wax% "fn f() -> i32 { 1; }"
example : tree = wax%[ast] "fn f() -> i32 { 1; }" := rfl
example : core = wax%[core] "fn f() -> i32 { 1; }" := rfl
example : tree = (wax%[ast] "fn f() -> i32 { 1; }" : List _) := rfl
example : core = wat% "(func (result i32) i32.const 1)" := rfl
#guard (Fragment.retractModule tree).isSome

example : (wax%[ast] "\nfn λ() {}").map (·.loc) = [⟨1, 11⟩] := rfl
example : wax%[ast] "\nfn λ() {}" = wax%[ast] r#"
fn λ() {}"# := rfl

-- Inferred without an expected type. The spelling inside the string cannot capture a Lean local.
def hinted := wax%[ast] "fn λ(c: i32) { #[likely] if c {} }"
#guard match hinted with
  | [⟨.func name _ _ (_, [i]) _, span⟩] =>
    name.loc == ⟨3, 5⟩ && span == ⟨0, 35⟩ &&
    i.hints.branch == some ⟨true, ⟨16, 25⟩⟩
  | _ => false
#guard (Fragment.retractModule hinted).isNone
example : wax%[core] "fn λ(c: i32) { #[likely] if c {} }" =
    wax%[core] "fn f(c: i32) { if c {} }" := rfl
example (c : Nat) : (c, hinted) = (c, wax%[ast] "fn λ(c: i32) { #[likely] if c {} }") := rfl

-- Parsing leaves open conditionals intact and does not require a well-typed program.
#guard (wax%[ast] "#[if(debug)] { fn f() {} }").length == 1
#guard (wax%[ast] "fn f() -> i32 { g(); }").length == 1

public structure Sample where
  waxSource : String
  watSource : String
  ast : Tree
  waxCore : Wasm.Module
  watCore : Wasm.Module
  legacy : Wasm.Module

local macro "sample% " a:str b:str : term =>
  `(Sample.mk $a $b (wax% $a) (wax% $a) (wat% $b) (wat3! $b))

/-- Named memory with initialized bytes, exports, implicit signatures, integers and floats. -/
@[expose] public def numeric := sample%
  r#"#[export = "mem"]
memory m: i32 [1] { data _ @ [0] = "hi"; }
#[export = "add"]
fn add(x: i32, y: i32) -> i32 { x + y; }
#[export = "twice"]
fn twice(x: f64) -> f64 { x + x; }"#
  r#"(module
    (memory $m (export "mem") 1)
    (data (memory $m) (i32.const 0) "hi")
    (func $add (export "add") (param $x i32) (param $y i32) (result i32)
      (i32.add (local.get $x) (local.get $y)))
    (func $twice (export "twice") (param $x f64) (result f64)
      local.get $x local.get $x f64.add))"#

/-- Adapted from Pipeline.MemoryCopyTests. The destination and source use different widths. -/
@[expose] public def copy := sample%
  r#"#[export = "dst"]
memory dst: i64 [1];
#[export = "src"]
memory src: i32 [1];
#[export = "copy"]
fn copy(p: i64) { dst.copy(src, p, 2, 3); }"#
  r#"(module
    (memory $dst (export "dst") i64 1)
    (memory $src (export "src") 1)
    (func (export "copy") (param $p i64)
      local.get $p i32.const 2 i32.const 3 memory.copy $dst $src))"#

example : numeric.waxCore = numeric.watCore := rfl
example : numeric.watCore = numeric.legacy := rfl
example : copy.waxCore = copy.watCore := rfl
example : copy.watCore = copy.legacy := rfl

/-- info: 'Silmaril.Wasm.Wax.Full.Quote.Tests.numeric' depends on axioms: [propext] -/
#guard_msgs in
#print axioms numeric

-- Fail closed. In particular, two failed encodings cannot compare equal.
private meta def agrees (s : Sample) : Bool := Id.run do
  let .ok ast := parseString s.waxSource | return false
  let .ok out := Pipeline.toOutput {} ast | return false
  let .ok (m, _) := Bridge.toCoreModule out.payload | return false
  let .ok bytes := Pipeline.compile {} s.waxSource.toUTF8 | return false
  let .ok w := Wasm.Tools.Parse.textModule s.watSource | return false
  return ast == s.ast && Wasm.Binaryen.Exe.canonicalModuleEq m s.waxCore &&
    Wasm.Binaryen.Exe.checkCoreInput bytes s.waxCore &&
    Wasm.Binaryen.Exe.canonicalModuleEq w s.watCore &&
    (Wasm.Validation.validate? s.waxCore).isSome

#guard agrees numeric
#guard agrees copy

-- The resolved payload is representable even when the emitted import framing is not.
-- See tests/wax-full/cases/functions/compact_imports_declared.wax.
def compact := sample%
  r#"#![feature = "compact-import-section"]
import "env" { memory m: i32 [1]; table t: &?func [1]; fn f(); }"#
  r#"(import "env" "m" (memory 1))
     (import "env" "t" (table 1 funcref))
     (import "env" "f" (func))"#

example : compact.waxCore = compact.watCore := rfl
#guard match Pipeline.compile {} compact.waxSource.toUTF8 with
  | .ok bytes => !(Wasm.Binary.Core.Decode.decodeModule bytes).isOk
  | .error _ => false

/-- error: wax%: selector disagrees with the expected target. -/
#guard_msgs in
#check (wax%[ast] "?" : Wasm.Module)

/-- error: wax%: selector disagrees with the expected target. -/
#guard_msgs in
#check (wax%[core] "?" : Tree)

/-- error: wax%: target unknown. Use wax%[ast] or wax%[core]. -/
#guard_msgs in
#check wax% "fn f() {}"

/-- error: wax%: target unknown. Use wax%[ast] or wax%[core]. -/
#guard_msgs in
#check (wax% "" : List _)

/-- error: wax%: unsupported target Bool. Expected Full.Module Loc or Wasm.Module. -/
#guard_msgs in
#check (wax% "" : Bool)

/-- error: wax%: expected a string literal. For dynamic input start with Full.parseString. -/
#guard_msgs in
#check wax%[core] numeric.waxSource

/-- error: wax%: expected a string literal. For dynamic input start with Full.parseString. -/
#guard_msgs in
#check wax%[ast] s!"{numeric.waxSource}"

/-- error: wax%: parse at 2:18 (UTF-8 bytes [28, 29)): Expecting an expression. -/
#guard_msgs in
#check wax%[ast] "fn λ() {}\nfn f() -> i32 { +; }"

/-- error: wax%: parse at 2:18 (UTF-8 bytes [28, 29)): Expecting an expression. -/
#guard_msgs in
#check wax%[core] r#"fn λ() {}
fn f() -> i32 { +; }"#

/-- error: wax%: typing: 32-33: unbound variable `g` -/
#guard_msgs in
#check wax%[core] "#[export = \"f\"]\nfn f() -> i32 { g(); }\n"

/-- error: wax%: Core projection requires closed conditions. Specialize the AST first. -/
#guard_msgs in
#check wax%[core] "#[if(debug)] { fn f() -> i32 { g(); } }"

/-- error: wax%: outside Core 3 projection: shared limits -/
#guard_msgs in
#check wax%[core] "memory mem: i32 [1, 4] shared;"

end Silmaril.Wasm.Wax.Full.Quote.Tests
