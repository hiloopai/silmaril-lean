module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

/-! # Tests of the calls lane, end to end

Each function is elaborated by the shared dispatcher with the registered lanes
(`Elab.elabFuncWith`), then lowered by the shared lowering (`Lower.lowerFuncWith`).
The lanes are the registered ones with `Calls.lane` in place of the interim
`DirectCall` lane, in the registry's order: control, numeric methods, calls last. Calls nested in operators, `let`s and conversions
therefore go through the real composition (section "Composition").

A few tests add a stand-in lane for `atomic::fence()` (the memory lane's, #7748) in
front of the registered ones, to exercise `become` around a call another lane owns.

The expected strings are the reference compiler's WAT, unfolded: `wax` v0.3.0, the
release binary `wax-linux-x86_64` (SHA-256 `b30db250…d7c9ed`), run with
`-X custom-descriptors -f wat`. `tests/wax-full/calls/calls.wax` is the whole source and
`calls.expected.wat` the reference output. `tests/wax-full/calls/reference.sh WAX`
regenerates and compares that output, and checks that the reference compiler rejects
every body rejected below. The first functions:

```
type ft = fn(x: i32) -> i32;
table t: &?ft [4];
table u: &?func [4];
fn id(x: i32) -> i32 { x; }
fn direct(a: i32) -> i32 { id(a + 1); }
fn tail(a: i32) -> i32 { become id(a); }
fn viaref(g: &ft, a: i32) -> i32 { g(a); }
fn tailref(g: &ft, a: i32) -> i32 { become g(a); }
fn indirect(i: i32) -> i32 { t[i](7); }
fn indirect2(i: i32) -> i32 { (u[i] as &ft)(7); }
fn indirect3(i: i32) -> i32 { (u[i] as &fn(i32) -> i32)(7); }
fn tailind(i: i32) -> i32 { become t[i](7); }
fn shadow(id: &ft) -> i32 { id(3); }
fn hinted(g: &ft) -> i32 { #[targets(id: 0.6)] g(1); }
```
-/

namespace Silmaril.Wasm.Wax.Full.Lower.CallsTests

meta section

open Target Elab

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def var (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def flt (s : String) : Instr Loc := e (.float s)
def bin (op : BinOp) (a b : Instr Loc) : Instr Loc := e (.binOp ⟨op, l⟩ a b)
def let1 (x : String) (t : Option ValType) (v : Instr Loc) : Instr Loc :=
  e (.let_ [(some (id x), t)] (some v))
def call (f : Instr Loc) (args : List (Instr Loc)) : Instr Loc := e (.call f args)
def become (f : Instr Loc) (args : List (Instr Loc)) : Instr Loc := e (.tailCall f args)
def tabGet (t : String) (i : Instr Loc) : Instr Loc := e (.arrayGet (var t) i)
def path (ns n : String) : Instr Loc := e (.path (id ns) (id n))
def ref (ft : String) : ValType := .ref ⟨false, .type_ (id ft)⟩
def hinted (ts : List (String × Nat)) (i : Instr Loc) : Instr Loc :=
  .mk i.desc i.info { i.hints with targets := some ⟨ts.map fun (f, p) => (id f, p), l⟩ }
def freq (n : Nat) (i : Instr Loc) : Instr Loc :=
  .mk i.desc i.info { i.hints with freq := some ⟨n, l⟩ }
def ref? (ft : String) : ValType := .ref ⟨true, .type_ (id ft)⟩
def castTo (t : ValType) (i : Instr Loc) : Instr Loc := e (.cast i (.valtype t))
def castFn (params : List ValType) (results : List ValType) (i : Instr Loc) : Instr Loc :=
  e (.cast i (.functype false ⟨params.map fun p => ⟨(none, p), l⟩, results⟩))

/-! ## The module -/

def ftSig : FuncSig := ⟨[.i32], [.i32]⟩
def ft64Sig : FuncSig := ⟨[.i64], [.i32]⟩

def fnType (params : List ValType) (results : List ValType) : SubType :=
  { typ := .func ⟨params.map fun p => ⟨(none, p), l⟩, results⟩, supertype := none, final := true,
    descriptor := none, describes := none }

/-- `{ x: i32 }`. -/
def structX : SubType :=
  { typ := .struct [⟨(id "x", { mutable := false, typ := .value .i32 }), l⟩], supertype := none,
    final := true, descriptor := none, describes := none }

def moduleEnv : ModuleEnv where
  types := [("ft", fnType [.i32] [.i32]), ("ft2", fnType [.i32] [.i32]),
    ("<func:id>", fnType [.i32] [.i32]), ("<func:id2>", fnType [.i32] [.i32]),
    ("k", { typ := .cont (id "ft"), supertype := none, final := true, descriptor := none,
            describes := none }),
    ("q", structX), ("q2", structX)]
  functions := [("id", ftSig), ("id2", ftSig), ("named", ftSig),
    ("multi", ⟨[.i32, .i64], [.i32, .i64]⟩), ("none", ⟨[], []⟩), ("w", ⟨[], [.i64]⟩), ("apply", ⟨[ref "ft", .i32], [.i32]⟩),
    ("apply2", ⟨[.ref ⟨true, .type_ (id "ft")⟩, .i32], [.i32]⟩), ("fq", ⟨[ref "q2"], [.i32]⟩)]
  tables := [("t", .i32, ⟨true, .type_ (id "ft")⟩), ("u", .i32, ⟨true, .func⟩),
    ("s", .i32, ⟨true, .extern⟩), ("t64", .i64, ⟨true, .type_ (id "ft")⟩),
    ("t2", .i32, ⟨true, .type_ (id "ft2")⟩)]

/-! ## A stand-in lane for `atomic::fence()` -/

def isFence {ι : Type} (i : Instr ι) : Bool :=
  match i.desc with
  | .call (.mk (.path ns n) _ _) [] => ns.desc == "atomic" && n.desc == "fence"
  | _ => false

def fenceE : ElabLane := ⟨"fence (stand-in)", fun _ i =>
  match i.desc with
  | .call (.mk (.path ns n) li _) [] =>
    if ns.desc == "atomic" && n.desc == "fence" then
      pure (some (.mk (.call (.mk (.path ns n) ⟨#[], li⟩ {}) []) ⟨#[], i.info⟩ i.hints))
    else pure none
  | _ => pure none⟩

def fenceL : LowerLane := ⟨"fence (stand-in)", fun _ i =>
  pure (if isFence i then some [.atomicFence] else none)⟩

/-! ## Rendering -/

def showIdx : TIdx → String | .id s => "$" ++ s | .num n => toString n
def showTy : TValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"
  | .ref ⟨n, .type x⟩ => s!"(ref {if n then "null " else ""}{showIdx x})"
  | .ref ⟨n, .exact x⟩ => s!"(ref {if n then "null " else ""}(exact {showIdx x}))"
  | _ => "?"
def showUse : TTypeUse → String
  | (some x, none) => s!"(type {showIdx x})"
  | (none, some f) =>
    " ".intercalate ((f.params.toList.map fun p => s!"(param {showTy p.2})") ++
      f.results.toList.map fun r => s!"(result {showTy r})")
  | _ => "?"
partial def showI : TInstr → String
  | .tableGet t => "table.get " ++ showIdx t
  | .structNew t => "struct.new " ++ showIdx t
  | .if _ bt th el =>
    let r := match bt with | some (.valType t) => s!" (result {showTy t})" | _ => ""
    s!"if{r} " ++ " ".intercalate (th.map showI) ++ " else " ++ " ".intercalate (el.map showI) ++ " end"
  | .localGet x => "local.get " ++ showIdx x
  | .localSet x => "local.set " ++ showIdx x
  | .const (.i32 s) => "i32.const " ++ s | .const (.i64 s) => "i64.const " ++ s
  | .const (.f64 s) => "f64.const " ++ s
  | .binOp (.i32 .mul) => "i32.mul" | .unOp (.i32 .eqz) => "i32.eqz"
  | .i32WrapI64 => "i32.wrap_i64" | .i64ExtendI32 .signed => "i64.extend_i32_s"
  | .arrayLen => "array.len" | .binOp (.i32 .rotl) => "i32.rotl"
  | .binOp (.i32 .add) => "i32.add"
  | .call f => "call " ++ showIdx f
  | .returnCall f => "return_call " ++ showIdx f
  | .callRef t => "call_ref " ++ showIdx t
  | .returnCallRef t => "return_call_ref " ++ showIdx t
  | .callIndirect t u => s!"call_indirect {showIdx t} {showUse u}"
  | .returnCallIndirect t u => s!"return_call_indirect {showIdx t} {showUse u}"
  | .refFunc f => "ref.func " ++ showIdx f
  | .refNull (.type x) => "ref.null " ++ showIdx x
  | .add128 => "i64.add128" | .mulWide .signed => "i64.mul_wide_s"
  | .atomicFence => "atomic.fence"
  | .return => "return"
  | .hinted h i =>
    let fq := match h.freq with | some n => s!"(@metadata.code.instr_freq {n}) " | none => ""
    let ts := match h.targets with
      | some ts => s!"(@metadata.code.call_targets {" ".intercalate (ts.map fun (f, p) =>
          s!"(target {showIdx f} {p}%)")}) "
      | none => ""
    fq ++ ts ++ showI i
  | _ => "?"

/-- Elaborate and lower one function with the given lanes; render its locals and body. -/
def compileCfg (cfg : Config) (ll : List LowerLane) (params : List (String × ValType))
    (results : List ValType) (body : List (Instr Loc)) (info : TypeInfo := {}) : String :=
  let ps := params.map fun (n, t) => (some (id n), t)
  let sign : FuncType := ⟨ps.map fun p => ⟨p, l⟩, results⟩
  match Elab.run moduleEnv (elabFuncWith cfg ps results body l) with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    match lowerFuncWith ll ⟨store, info⟩ (id "f") none (some sign) typed [] with
    | .ok (.func _ _ locals code _ _) =>
      " ".intercalate (locals.map (fun (n, t) => s!"(local ${n.getD "?"} {showTy t})")
        ++ code.map showI)
    | .ok _ => "?"
    | .error m => "lower error: " ++ m

def compileWith (le : List ElabLane) := compileCfg { lanes := le }

/-- Each function's reference type, as the module driver registers it: a declared type
(`fn named: ft`), or the type synthesized for an inline signature (`<func:id>`). -/
def funcRefs : List (String × String × Bool) :=
  [("id", "<func:id>", false), ("id2", "<func:id2>", false), ("named", "ft", false)]

/-- The registered lanes, with the calls lane in place of the interim `DirectCall`
lane (as the integrator will wire it). -/
def elabLanes : List ElabLane := [Elab.Control.lane, Elab.Methods.lane, Elab.Calls.laneWith funcRefs]
def lowerLanes : List LowerLane := [Lower.Control.lane, Lower.Methods.lane, Lower.Calls.lane]

def compile := compileWith elabLanes lowerLanes

/-! ## Positive tests: each matches the reference WAT -/

-- fn direct(a: i32) -> i32 { id(a + 1); }
#guard compile [("a", .i32)] [.i32] [call (var "id") [bin .add (var "a") (int "1")]] ==
  "local.get $a i32.const 1 i32.add call $id"
-- fn tail(a: i32) -> i32 { become id(a); }
#guard compile [("a", .i32)] [.i32] [become (var "id") [var "a"]] ==
  "local.get $a return_call $id"
-- fn viaref(g: &ft, a: i32) -> i32 { g(a); }
#guard compile [("g", ref "ft"), ("a", .i32)] [.i32] [call (var "g") [var "a"]] ==
  "local.get $a local.get $g call_ref $ft"
-- fn tailref(g: &ft, a: i32) -> i32 { become g(a); }
#guard compile [("g", ref "ft"), ("a", .i32)] [.i32] [become (var "g") [var "a"]] ==
  "local.get $a local.get $g return_call_ref $ft"
-- fn indirect(i: i32) -> i32 { t[i](7); }
#guard compile [("i", .i32)] [.i32] [call (tabGet "t" (var "i")) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $t (type $ft)"
-- fn indirect2(i: i32) -> i32 { (u[i] as &ft)(7); }
#guard compile [("i", .i32)] [.i32]
    [call (e (.cast (tabGet "u" (var "i")) (.valtype (ref "ft")))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $u (type $ft)"
-- fn indirect3(i: i32) -> i32 { (u[i] as &fn(i32) -> i32)(7); }: the inline type use
-- stays inline.
#guard compile [("i", .i32)] [.i32]
    [call (e (.cast (tabGet "u" (var "i")) (.functype false ⟨[⟨(none, .i32), l⟩], [.i32]⟩))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $u (param i32) (result i32)"
-- fn tailind(i: i32) -> i32 { become t[i](7); }
#guard compile [("i", .i32)] [.i32] [become (tabGet "t" (var "i")) [int "7"]] ==
  "i32.const 7 local.get $i return_call_indirect $t (type $ft)"
-- fn shadow(id: &ft) -> i32 { id(3); }: a local shadows the function, so `call_ref`.
#guard compile [("id", ref "ft")] [.i32] [call (var "id") [int "3"]] ==
  "i32.const 3 local.get $id call_ref $ft"
-- fn hinted(g: &ft) -> i32 { #[targets(id: 0.6)] g(1); }
#guard compile [("g", ref "ft")] [.i32] [hinted [("id", 60)] (call (var "g") [int "1"])] ==
  "i32.const 1 local.get $g (@metadata.code.call_targets (target $id 60%)) call_ref $ft"

/-! Second reference module:

```
type ft = fn(x: i32) -> i32;
fn id(x: i32) -> i32 { x; }
fn named: ft { 1; }
fn apply(g: &ft, x: i32) -> i32 { g(x); }
fn p() -> i32 { apply(named, 2); }
fn multi(a: i32, b: i64) -> (i32, i64) { a; b; }
fn usemulti() -> (i32, i64) { multi(1, 2); }
fn none() { }
fn callnone() { none(); }
fn exactref(g: &!ft) -> i32 { g(5); }          // -X custom-descriptors
fn wide(a: i64, b: i64) -> (i64, i64) { i64::mul_wide_s(a, b); }
fn wide4(a: i64, b: i64) -> (i64, i64) { become i64::add128(a, b, a, b); }
fn fence() { atomic::fence(); }               // memory lane (#7748)
fn h2(g: &ft) -> i32 { #[targets(id: 0.25, id2: 0.5)] become g(1); }
fn nested(a: i32) -> i32 { id(id2(a)); }
fn ind64() -> i32 { t64[0](7); }               // table t64: i64 &?ft [4];
```
-/

-- fn p() -> i32 { apply(named, 2); }: a function used as a value is `ref.func`.
#guard compile [] [.i32] [call (var "apply") [var "named", int "2"]] ==
  "ref.func $named i32.const 2 call $apply"
-- Without the function reference types, a function used as a value is reported.
#guard compileWith [Elab.Control.lane, Elab.Methods.lane, Elab.Calls.lane] lowerLanes [] [.i32]
    [call (var "apply") [var "named", int "2"]] ==
  "elab error: function `named` has no registered type"
#guard compile [] [.i32, .i64] [call (var "multi") [int "1", int "2"]] ==
  "i32.const 1 i64.const 2 call $multi"
#guard compile [] [] [call (var "none") []] == "call $none"
#guard compile [("g", .ref ⟨false, .exact (id "ft")⟩)] [.i32] [call (var "g") [int "5"]] ==
  "i32.const 5 local.get $g call_ref $ft"
#guard compile [("a", .i64), ("b", .i64)] [.i64, .i64] [call (path "i64" "mul_wide_s") [var "a", var "b"]] ==
  "local.get $a local.get $b i64.mul_wide_s"
-- An intrinsic has no tail form: its results are returned.
#guard compile [("a", .i64), ("b", .i64)] [.i64, .i64]
    [become (path "i64" "add128") [var "a", var "b", var "a", var "b"]] ==
  "local.get $a local.get $b local.get $a local.get $b i64.add128 return"
#guard compile [("g", ref "ft")] [.i32] [hinted [("id", 25), ("id2", 50)] (become (var "g") [int "1"])] ==
  "i32.const 1 local.get $g (@metadata.code.call_targets (target $id 25%) (target $id2 50%)) return_call_ref $ft"
#guard compile [("a", .i32)] [.i32] [call (var "id") [call (var "id2") [var "a"]]] ==
  "local.get $a call $id2 call $id"
-- A table with 64-bit addresses takes an `i64` index (a small literal settles to it).
#guard compile [] [.i32] [call (tabGet "t64" (int "0")) [int "7"]] ==
  "i32.const 7 i64.const 0 call_indirect $t64 (type $ft)"

/-! ## Composition through the shared dispatcher (`tests/wax-full/calls/compose.wax`)

Calls nested in operators, `let`s and conversions, and calls in a tail call's
arguments, elaborated and lowered by the registered lanes. Each matches the reference
WAT (`compose.expected.wat`), unfolded:

```
fn n1(x: i32) -> i32 { id(x) + 1; }
fn n2(x: i32) -> i32 { let y = id(x) * 2; y; }
fn n3(x: i32) -> i32 { !id(x); }
fn n6(x: i32) -> i32 { become id(id(x) + 1); }
fn n7(i: i32, x: i32) -> i32 { t[i](x) + id(x); }
fn n8(x: i32) -> i32 { let a = id(x); let b = t[a](a); a + b; }
fn n9(x: i64) -> i64 { id(x as i32) as i64_s; }
```

Plus the two that use a function as a value:

```
fn n4() -> i32 { let g = id; g(2); }
fn n5() -> i32 { let g: &ft = named; g(2); }
```
-/

#guard compile [] [.i32] [let1 "g" none (var "id"), call (var "g") [int "2"]] ==
  "(local $g (ref $<func:id>)) ref.func $id local.set $g i32.const 2 local.get $g call_ref $<func:id>"
#guard compile [] [.i32] [let1 "g" (some (ref "ft")) (var "named"), call (var "g") [int "2"]] ==
  "(local $g (ref $ft)) ref.func $named local.set $g i32.const 2 local.get $g call_ref $ft"

#guard compile [("x", .i32)] [.i32] [bin .add (call (var "id") [var "x"]) (int "1")] ==
  "local.get $x call $id i32.const 1 i32.add"
#guard compile [("x", .i32)] [.i32]
    [let1 "y" none (bin .mul (call (var "id") [var "x"]) (int "2")), var "y"] ==
  "(local $y i32) local.get $x call $id i32.const 2 i32.mul local.set $y local.get $y"
#guard compile [("x", .i32)] [.i32] [e (.unOp ⟨.not, l⟩ (call (var "id") [var "x"]))] ==
  "local.get $x call $id i32.eqz"
#guard compile [("x", .i32)] [.i32] [become (var "id") [bin .add (call (var "id") [var "x"]) (int "1")]] ==
  "local.get $x call $id i32.const 1 i32.add return_call $id"
#guard compile [("i", .i32), ("x", .i32)] [.i32]
    [bin .add (call (tabGet "t" (var "i")) [var "x"]) (call (var "id") [var "x"])] ==
  "local.get $x local.get $i call_indirect $t (type $ft) local.get $x call $id i32.add"
#guard compile [("x", .i32)] [.i32]
    [let1 "a" none (call (var "id") [var "x"]), let1 "b" none (call (tabGet "t" (var "a")) [var "a"]),
     bin .add (var "a") (var "b")] ==
  "(local $a i32) (local $b i32) local.get $x call $id local.set $a local.get $a local.get $a call_indirect $t (type $ft) local.set $b local.get $a local.get $b i32.add"
#guard compile [("x", .i64)] [.i64]
    [e (.cast (call (var "id") [e (.cast (var "x") (.valtype .i32))]) (.signedtype .i64 .signed false))] ==
  "local.get $x i32.wrap_i64 call $id i64.extend_i32_s"

/-! ## Hints on calls (`tests/wax-full/calls/hints.wax`)

Every representable call hint is kept, on the call instruction. The AST carries a
frequency as its wire byte, which the parser computes from `#[freq = r]` as
`max 1 (min 64 (⌊log₂ r⌋ + 32))` (`Hints.freq_of_ratio`): `#[freq = 4]` is 34,
`#[freq = 2]` is 33, `#[always_opt]` is 127. The rendering shows the byte.

```
fn h1(g: &ft) -> i32 { #[freq = 4] g(1); }               → instr_freq on call_ref
fn h2(a: i32) -> i32 { #[freq = 4] id(a); }               → instr_freq on call
fn h4(i: i32) -> i32 { #[targets(id: 0.5)] t[i](7); }     → call_targets on call_indirect
fn h5(i: i32) -> i32 { #[always_opt] become t[i](7); }    → instr_freq on return_call_indirect
fn h6(g: &ft) -> i32 { #[targets(id: 0.5)] #[freq = 2] g(1); }  → both, on call_ref
fn h7(i: i32) -> i32 { 7; t[i]; #[targets(id: 0.5)] _(_); }     → call_targets on the bare call_ref
```

`h7` waits for holes and `t[i]` as a value (see the decompiler-facing section).
-/

#guard compile [("g", ref "ft")] [.i32] [freq 34 (call (var "g") [int "1"])] ==
  "i32.const 1 local.get $g (@metadata.code.instr_freq 34) call_ref $ft"
#guard compile [("a", .i32)] [.i32] [freq 34 (call (var "id") [var "a"])] ==
  "local.get $a (@metadata.code.instr_freq 34) call $id"
#guard compile [("i", .i32)] [.i32] [hinted [("id", 50)] (call (tabGet "t" (var "i")) [int "7"])] ==
  "i32.const 7 local.get $i (@metadata.code.call_targets (target $id 50%)) call_indirect $t (type $ft)"
#guard compile [("i", .i32)] [.i32] [freq 127 (become (tabGet "t" (var "i")) [int "7"])] ==
  "i32.const 7 local.get $i (@metadata.code.instr_freq 127) return_call_indirect $t (type $ft)"
#guard compile [("g", ref "ft")] [.i32] [freq 33 (hinted [("id", 50)] (call (var "g") [int "1"]))] ==
  "i32.const 1 local.get $g (@metadata.code.instr_freq 33) (@metadata.code.call_targets (target $id 50%)) call_ref $ft"

/-! Hint shapes the reference compiler rejects. A hint lands on the call's last
instruction; on an intrinsic that is not a call, and `become` on an intrinsic is a
`return`. The validator `wax` runs on its output rejects these (`check_hints`), so no
call hint is ever silently dropped. -/

def lowerRejects (results : List ValType) (params : List (String × ValType))
    (body : List (Instr Loc)) (msg : String) : Bool :=
  let r := compile params results body
  r.startsWith "lower error" && (r.splitOn msg).length > 1

-- #[targets(id: 0.5)] i64::add128(a, b, a, b);
#guard lowerRejects [.i64, .i64] [("a", .i64), ("b", .i64)]
  [hinted [("id", 50)] (call (path "i64" "add128") [var "a", var "b", var "a", var "b"])]
  "A call-target hint may only prefix an indirect call"
-- #[freq = 4] become i64::add128(a, b, a, b);
#guard lowerRejects [.i64, .i64] [("a", .i64), ("b", .i64)]
  [freq 34 (become (path "i64" "add128") [var "a", var "b", var "a", var "b"])]
  "An instruction-frequency hint may only prefix a call or a control instruction"

/-! ## Explicit type uses keep their index (`tests/wax-full/calls/indices.wax`)

`ft` and `ft2` are structurally equal (`fn(i32) -> i32`). The text type use decides the
binary index after resolution (T3): a named use keeps its own type, and an inline
signature takes the first structurally equal type, or a new one. Reference binary
(`wasm-tools print`):

| Source | Text type use | Binary (names stripped) |
| --- | --- | --- |
| `(u[i] as &ft2)(7)` | `(type $ft2)` | `call_indirect 0 (type 1)` |
| `(u[i] as &fn(i32) -> i32)(7)` | `(param i32) (result i32)` | `call_indirect 0 (type 0)` |
| `t2[i](7)` | `(type $ft2)` | `call_indirect 1 (type 1)` |
| `g(7)`, `g: &ft2` | `$ft2` | `call_ref 1` |
| `(u[i] as &fn(i64) -> i32)(7)` | `(param i64) (result i32)` | `call_indirect 0 (type 3)` (appended) |

The lowering produces exactly the text type uses of the middle column; the section
"Explicit type uses keep their binary index" below resolves them with the T3 resolver
and checks the binary column.
-/

#guard compile [("i", .i32)] [.i32] [call (castTo (ref "ft2") (tabGet "u" (var "i"))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $u (type $ft2)"
#guard compile [("i", .i32)] [.i32] [call (castFn [.i32] [.i32] (tabGet "u" (var "i"))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $u (param i32) (result i32)"
#guard compile [("i", .i32)] [.i32] [call (tabGet "t2" (var "i")) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $t2 (type $ft2)"
#guard compile [("g", ref "ft2")] [.i32] [call (var "g") [int "7"]] ==
  "i32.const 7 local.get $g call_ref $ft2"
#guard compile [("i", .i32)] [.i32] [call (castFn [.i64] [.i32] (tabGet "u" (var "i"))) [int "7"]] ==
  "i64.const 7 local.get $i call_indirect $u (param i64) (result i32)"

/-! ## Decompiler-facing shapes: `call_indirect` vs `table.get` + `call_ref`
(`tests/wax-full/calls/decompile.wax`)

Every Wax spelling of an indirect call through a table of `&?ft` elements lowers to
`call_indirect`: `t[i](7)`, `(t[i] as &?ft)(7)` and `(t[i] as &ft)(7)`. The other
sequence, `i32.const 7; local.get $i; table.get $t; call_ref $ft`, is reproduced exactly,
with no new local, only by stack holes:

```
fn a(i: i32) -> i32 { 7; t[i]; _(_); }
```

`let r = t[i]; r(7);` gives the same calls but declares a local `$r`. The reference
decompiler turns both `a` and the `call_indirect` functions into `t[i](7)`, so `a` is
the minimal counterexample to an exact round trip through it: the bytes change from
`table.get 0; call_ref 0` to `call_indirect 0 0`. The two differ only in their trap
message on a null element.

`a` needs the core's holes and the memory lane's `t[i]` as a value, so it is checked
with every registered lane, in the last section. Here, with only the control, methods
and calls lanes, it is declined (`t[i]` as a value is the memory lane's).
-/

#guard compile [("i", .i32)] [.i32] [call (castTo (ref? "ft") (tabGet "t" (var "i"))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $t (type $ft)"
#guard compile [("i", .i32)] [.i32] [call (castTo (ref "ft") (tabGet "t" (var "i"))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $t (type $ft)"
-- `7; t[i]; _(_);` without the memory lane: `t[i]` as a value is not elaborated.
#guard (compile [("i", .i32)] [.i32] [int "7", tabGet "t" (var "i"), call (e .hole) [e .hole]]).startsWith
  "elab error: not elaborated yet"

/-! ## Rejections: each is rejected by the reference compiler too

The reference diagnostics, for the body of `fn t(g: &ft) -> i32 { … }` with tables
`u: &?func` and `s: &?extern`:

| Body | Reference diagnostic |
| --- | --- |
| `id(x: 1);` | Labelled arguments are only allowed for the 'offset', 'align' and 'lane' … |
| `#[targets(id: 0.5)] id(1);` | A call-target hint may only prefix an indirect call. … |
| `#[targets(g: 0.5)] g(1);` | The function 'g' is not bound. |
| `#[targets(id: 0.6, id2: 0.6)] g(1);` | The call-target frequencies add up to 120%, … |
| `id(1, 2);`, `id();` | This instruction expects 1 operand(s) but … |
| `id(1.5);` | This expression has type 'float' but is expected to have type 'i32'. |
| `become w();` (`w` returns `i64`) | This expression has type 'i64' but is expected … 'i32'. |
| `let x = 1; x(2);` | Expected function. |
| `u[0](7);` | Expected function. |
| `(s[0] as &ft)(1);` | This value of type '&?extern' cannot be cast to the target type. |
| `i64::add128;` | The qualified name 'i64::add128' can only be used as a function call. |
| `i64::foo(1);`, `foo::bar(1);` | There is no '…' intrinsic. |
| `i64::add128(1, 2);` | This instruction expects 4 operand(s) but 2 … |
-/

def rejects (body : List (Instr Loc)) (msg : String) : Bool :=
  let r := compile [("g", ref "ft")] [.i32] body
  r.startsWith "elab error" && (r.splitOn msg).length > 1

#guard rejects [call (var "id") [e (.labelled (id "x") (int "1"))]] "Labelled arguments"
#guard rejects [call (var "g") [e (.labelled (id "x") (int "1"))]] "Labelled arguments"
#guard rejects [e (.labelled (id "x") (int "1"))] "Labelled arguments"
#guard rejects [hinted [("id", 50)] (call (var "id") [int "1"])] "may only prefix an indirect call"
#guard rejects [hinted [("id", 50)] (become (var "id") [int "1"])] "may only prefix an indirect call"
#guard rejects [hinted [("g", 50)] (call (var "g") [int "1"])] "unbound function `g`"
#guard rejects [hinted [("id", 60), ("id2", 60)] (call (var "g") [int "1"])] "add up to 120%"
#guard rejects [call (var "id") [int "1", int "2"]] "expected 1 arguments, 2 provided"
#guard rejects [call (var "id") []] "expected 1 arguments, 0 provided"
#guard rejects [call (var "id") [flt "1.5"]] "type mismatch"
#guard rejects [become (var "w") []] "type mismatch"
#guard rejects [let1 "x" none (int "1"), call (var "x") [int "2"]] "Expected function."
#guard rejects [call (tabGet "u" (int "0")) [int "7"]] "Expected function."
#guard rejects [call (e (.cast (tabGet "s" (int "0")) (.valtype (ref "ft")))) [int "1"]]
  "does not hold function references"
#guard rejects [path "i64" "add128"] "can only be used as a function call"
#guard rejects [call (path "i64" "foo") [int "1"]] "unknown intrinsic `i64::foo`"
#guard rejects [call (path "foo" "bar") [int "1"]] "unknown intrinsic `foo::bar`"
#guard rejects [call (path "i64" "add128") [int "1", int "2"]] "expected 4 arguments, 2 provided"

/-! ## Calls owned by other lanes: `v128::`, `atomic::fence` and continuation constructors

A method call is not declined: the method lanes are tried first, and one that reaches
the calls lane is a call through a struct field, whose callee goes through the
dispatcher (here Body, which has no gc lane). -/

-- The calls lane declines them, so the dispatcher can offer the `call` node to the
-- lane that owns it.
def declined (callee : Instr Loc) : Bool :=
  (Elab.Calls.elab? (Elab.Calls.envOf moduleEnv) { elabInstr := fun j => fail j.info "", elabSeq := fun _ => fail l "" }
    (call callee [])).isNone &&
    !Lower.Calls.owns callee
#guard declined (path "v128" "bitselect")
#guard declined (path "k" "new")
#guard declined (path "atomic" "fence")
#guard !declined (e (.structGet (var "g") (id "f")))
#guard rejects [call (e (.structGet (var "g") (id "f"))) [int "1"]] "owned by the gc lane"
-- An unknown namespace stays this lane's, and is reported as an unknown intrinsic.
#guard !declined (path "foo" "bar") && !declined (var "g") && !declined (tabGet "t" (int "0"))

/-! ## `become` around a call another lane owns

The tail call stays with this lane: the inner `call` goes through the dispatcher (here
to the `atomic::fence` stand-in), and the result is re-tagged. As upstream, an
intrinsic has no tail form, so a `return` follows, and a hint lands on that `return`.

```
fn f() { become atomic::fence(); }          → atomic.fence return
fn f() { #[freq = 4] become atomic::fence(); }   → rejected: frequency hint on `return`
fn f(c: &k) { become c.resume(); }               → rejected: become on stack switching
```
-/

def withFence := compileWith (fenceE :: elabLanes) (fenceL :: lowerLanes)

/-- A stand-in for the gc lane's array methods (#7749): `a.length()` on an `i64`
receiver here, so that it is not a struct-field call, leaves an `i32` (`array.len`). -/
def isLen {ι : Type} (i : Instr ι) : Bool :=
  match i.desc with
  | .call (.mk (.structGet _ m) _ _) [] => m.desc == "length"
  | _ => false
def lenE : ElabLane := ⟨"length (stand-in)", fun h i =>
  match i.desc with
  | .call (.mk (.structGet r m) fi _) [] =>
    if m.desc == "length" then do
      let r' ← h.elabInstr r
      return some (.mk (.call (.mk (.structGet r' m) ⟨#[], fi⟩ {}) []) ⟨#[← fresh (.valtype i32)], i.info⟩ i.hints)
    else pure none
  | _ => pure none⟩
def lenL : LowerLane := ⟨"length (stand-in)", fun h i =>
  match i.desc with
  | .call (.mk (.structGet r _) _ _) [] => if isLen i then do
      return some ((← h.lowerInstr r) ++ [.arrayLen]) else pure none
  | _ => pure none⟩
def withLen := compileWith (lenE :: elabLanes) (lenL :: lowerLanes)

-- `become a.length()`: the method call is offered to the dispatcher (the array-method
-- stand-in claims it), then returned.
#guard withLen [("a", .i64)] [.i32] [become (e (.structGet (var "a") (id "length"))) []] ==
  "local.get $a array.len return"
-- `become x.rotl(1)`: the numeric method, then `return`.
#guard compile [("x", .i32)] [.i32] [become (e (.structGet (var "x") (id "rotl"))) [int "1"]] ==
  "local.get $x i32.const 1 i32.rotl return"

#guard withFence [] [] [become (path "atomic" "fence") []] == "atomic.fence return"
#guard (withFence [] [] [freq 34 (become (path "atomic" "fence") [])]).startsWith
  "lower error: An instruction-frequency hint may only prefix a call or a control instruction"
-- Without the memory lane, the declined call is reported by the dispatcher.
#guard (compile [] [] [become (path "atomic" "fence") []]).startsWith "elab error: not elaborated yet"
#guard rejects [become (e (.structGet (var "g") (id "resume"))) []] "stack-switching"
#guard rejects [become (path "k" "new") [var "g"]] "stack-switching"

/-! ## Reference arguments: check position and the shared reference relation

Arguments are elaborated in check position against their parameters
(`Hooks.elabChecked`, upstream's `typed_check`): a lane's check mode may use the
expected type, and otherwise the value is checked with `checkWith`, which asks the gc
lane's relation (`RefOps.sub`). Without it only equal types are decided (by name, not by
where they were written). The stand-ins below play the gc lane's part: a relation that
decides nullability widening, and a check mode that types `null` at the expected type
(lowered as `ref.null`).
-/

#guard compile [("g", .ref ⟨false, .type_ ⟨"ft", ⟨5, 10⟩⟩⟩)] [.i32] [call (var "apply") [var "g", int "2"]] ==
  "local.get $g i32.const 2 call $apply"
-- Without the gc relation, `&ft` for `&?ft` is reported as the gc lane's.
#guard (compile [("g", ref "ft")] [.i32] [call (var "apply2") [var "g", int "2"]]).startsWith
  "elab error: reference subtyping is not elaborated yet"

/-- A stand-in for `GC.refOps`: equal heap types with nullability widening. -/
def widening : RefOps where
  sub _ c e := do
    match ← getT c, e.typ with
    | .valtype ⟨.ref a, _⟩, .ref b =>
      if a.typ.noLoc == b.typ.noLoc then return some (!a.nullable || b.nullable) else return none
    | _, _ => return none

/-- A stand-in for a check mode: `null` takes the expected reference type. -/
def nullChecked : Hooks → IValType → Instr Loc → ElabM (Option TypedInstr) := fun _ t i =>
  match i.desc, t.typ with
  | .null, .ref r => if r.nullable then do
      return some (.mk .null ⟨#[← fresh (.valtype t)], i.info⟩ i.hints) else pure none
  | _, _ => pure none
def nullL : LowerLane := ⟨"null (stand-in)", fun _ i => do
  match i.desc with
  | .null => match (← read).valType? i with
    | some (.ref ⟨_, .type_ x⟩) => pure (some [.refNull (.type (.id x.desc))])
    | _ => pure none
  | _ => pure none⟩

def withGc := compileCfg { lanes := elabLanes, refs := widening, checked := [nullChecked] }
  (nullL :: lowerLanes)

#guard withGc [("g", ref "ft")] [.i32] [call (var "apply2") [var "g", int "2"]] ==
  "local.get $g i32.const 2 call $apply2"
#guard withGc [("h", ref? "ft")] [.i32] [call (var "apply") [var "h", int "2"]] ==
  "elab error: type mismatch"
-- `apply2(null, 2)`: `null` is elaborated against the parameter `&?ft`.
#guard withGc [] [.i32] [call (var "apply2") [e .null, int "2"]] ==
  "ref.null $ft i32.const 2 call $apply2"

/-! ## Explicit type uses keep their binary index (T3 resolver)

`tests/wax-full/calls/indices.wax`, lowered function by function with the registered
lanes, assembled into a text module with its two types and two tables, and resolved to
the binary instance (`Resolve.module_`, T3). `ft` and `ft2` are structurally equal
(`fn(i32) -> i32`), each in its own recursion group.

The `call_indirect`/`call_ref` immediates must equal the reference binary's
(`indices.expected.binary.txt`, `wasm-tools print` after `strip -a`):

| Function | Text type use | Binary |
| --- | --- | --- |
| `n1`: `(u[i] as &ft2)(7)` | `(type $ft2)` | `call_indirect 0 (type 1)` |
| `n2`: `(u[i] as &fn(i32) -> i32)(7)` | inline | `call_indirect 0 (type 0)`: the first equal type |
| `n3`: `t2[i](7)` | `(type $ft2)` | `call_indirect 1 (type 1)` |
| `n4`: `g(7)`, `g: &ft2` | `$ft2` | `call_ref 1` |
| `n5`: `(u[i] as &fn(i64) -> i32)(7)` | inline | `call_indirect 0 (type 3)`: appended after `n4`'s signature (type 2) |

The named uses keep the index of the type they name even though an equal type comes
first; this is `Resolve.typeUse_explicit` applied to the lowering's output.
-/

def ftDecl (name : String) : Text.ModuleField :=
  .types #[(some name, { typ := .func ⟨#[(some "x", .i32)], #[.i32]⟩, supertype := none, final := true })]

def idxEnv : ModuleEnv :=
  { moduleEnv with
    tables := [("u", .i32, ⟨true, .func⟩), ("t2", .i32, ⟨true, .type_ (id "ft2")⟩)] }

/-- Elaborate and lower one function to a module field. -/
def lowerFn (name : String) (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : Except String Text.ModuleField := do
  let ps := params.map fun (n, t) => (some (id n), t)
  let sign : FuncType := ⟨ps.map fun p => ⟨p, l⟩, results⟩
  match Elab.run idxEnv (elabFuncWith { lanes := elabLanes } ps results body l) with
  | .error d => .error d.message
  | .ok (typed, store) => lowerFuncWith lowerLanes ⟨store, {}⟩ (id name) none (some sign) typed []

def fns : List (Except String Text.ModuleField) :=
  [ lowerFn "n1" [("i", .i32)] [.i32] [call (castTo (ref "ft2") (tabGet "u" (var "i"))) [int "7"]],
    lowerFn "n2" [("i", .i32)] [.i32] [call (castFn [.i32] [.i32] (tabGet "u" (var "i"))) [int "7"]],
    lowerFn "n3" [("i", .i32)] [.i32] [call (tabGet "t2" (var "i")) [int "7"]],
    lowerFn "n4" [("g", ref "ft2")] [.i32] [call (var "g") [int "7"]],
    lowerFn "n5" [("i", .i32)] [.i32] [call (castFn [.i64] [.i32] (tabGet "u" (var "i"))) [int "7"]] ]

def textModule : Except String Text.Module := do
  let fs ← fns.mapM (fun x => x)
  return { fields := [ftDecl "ft", ftDecl "ft2",
    .table (some "u") ⟨⟨4, none, .i32, none, false⟩, ⟨true, .func⟩⟩ .default [],
    .table (some "t2") ⟨⟨4, none, .i32, none, false⟩, ⟨true, .type (.id "ft2")⟩⟩ .default []] ++ fs }

/-- The call immediates of each resolved body, rendered as `wasm-tools` prints them. -/
def callImmediates : Except String (List String) := do
  let out ← Resolve.module_ {} (← textModule)
  return out.payload.code.flatMap fun c => c.body.filterMap fun
    | .callIndirect 0 t => some s!"call_indirect (type {t})"
    | .callIndirect tab t => some s!"call_indirect {tab} (type {t})"
    | .callRef t => some s!"call_ref {t}"
    | _ => none

-- `indices.expected.binary.txt`, line for line.
#guard callImmediates == .ok
  ["call_indirect (type 1)", "call_indirect (type 0)", "call_indirect 1 (type 1)", "call_ref 1",
   "call_indirect (type 3)"]


/-! ## With every registered lane (`Elab.configFor`, `Lower.lanes`)

The registry's full configuration: memory, SIMD, gc (with its reference relation and
check mode) and handlers before the calls lane. Each case matches wax v0.3.0
(`calls.wax` and `decompile.wax`):

```
fn lit() -> i32 { fq({x: 1}); }                        // q and q2 are both { x: i32 }
fn a(i: i32) -> i32 { 7; t[i]; _(_); }                  // decompile.wax
fn ifbecome(c: i32) -> i32 { if c { become id(1); } else { become id(2); } }   // calls.wax
```
-/

/-- The module's struct field names (`struct_field_names`), which the gc lowering reads. -/
def fieldNames : TypeInfo := { structFields := fun n => if n == "q" || n == "q2" then some ["x"] else none }

def full (params : List (String × ValType)) (results : List ValType) (body : List (Instr Loc)) :=
  compileCfg (Elab.configFor funcRefs) Lower.lanes params results body fieldNames

-- The struct literal argument takes the parameter's type (`typed_check`): `$q2`, not `$q`.
#guard full [] [.i32] [call (var "fq") [e (.struct none [(id "x", some (int "1"))])]] ==
  "i32.const 1 struct.new $q2 call $fq"
-- The decompiler-facing shape: `table.get` + `call_ref`, no new local (holes).
-- Holes are matched to stack values by their source location, as a parse gives them.
#guard full [("i", .i32)] [.i32]
    [int "7", tabGet "t" (var "i"), call (.mk .hole ⟨20, 21⟩ {}) [.mk .hole ⟨22, 23⟩ {}]] ==
  "i32.const 7 local.get $i table.get $t call_ref $ft"
-- Both branches end in `become`: the `if` takes the function's result type.
#guard full [("c", .i32)] [.i32]
    [e (.if_ none ⟨[], []⟩ (var "c") ⟨[become (var "id") [int "1"]], l⟩
      (some ⟨[become (var "id") [int "2"]], l⟩))] ==
  "local.get $c if (result i32) i32.const 1 return_call $id else i32.const 2 return_call $id end"

end

end Silmaril.Wasm.Wax.Full.Lower.CallsTests
