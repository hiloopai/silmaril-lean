module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs

/-! # Tests of the calls lane, end to end

Each function is elaborated with the calls lane (`Elab.Calls.elab?`) in front of the
numeric and locals dispatcher (`Elab.elabInstr`), then lowered with `Lower.Calls.lower?`
in front of `Lower.lowerInstr`. The two local dispatchers `elabI` and `lowerI` stand in
for the shared wiring. Only the calls lane recurses through them: Body's own recursion
does not reach a call nested in an operator, so every call here is at statement level
or inside another call's arguments.

The local function driver `elabF` repeats `elabFunc`'s result and reachability checks
with `elabI` as the dispatcher; `become` leaves the stack polymorphic.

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

def moduleEnv : ModuleEnv where
  functions := [("id", ftSig), ("id2", ftSig), ("named", ftSig),
    ("multi", ⟨[.i32, .i64], [.i32, .i64]⟩), ("none", ⟨[], []⟩), ("w", ⟨[], [.i64]⟩), ("apply", ⟨[ref "ft", .i32], [.i32]⟩),
    ("apply2", ⟨[.ref ⟨true, .type_ (id "ft")⟩, .i32], [.i32]⟩)]

def callsEnv : Elab.Calls.Env where
  funcTypes := [("ft", ftSig), ("ft2", ftSig), ("<func:id>", ftSig), ("<func:id2>", ftSig)]
  funcRefs := [("id", "<func:id>", false), ("id2", "<func:id2>", false), ("named", "ft", false)]
  tables := [("t", { elem := ⟨true, .type_ (id "ft")⟩ }), ("u", { elem := ⟨true, .func⟩ }),
    ("s", { elem := ⟨true, .extern⟩ }), ("t64", { addr := .i64, elem := ⟨true, .type_ (id "ft")⟩ }),
    ("t2", { elem := ⟨true, .type_ (id "ft2")⟩ })]
  contTypes := ["k"]

def lowerEnv : Lower.Calls.Env where
  functions := moduleEnv.functions.map (·.1)
  tables := callsEnv.tables.map fun (n, t) => (n, t.elem)

/-! ## Local dispatchers (the wiring stand-ins) -/

/-- A stand-in for the memory lane's `atomic::fence()` (#7748), so that a tail call of a
call another lane owns can be tested: the calls lane declines the call and handles the
`become` around it. -/
def isFence {ι : Type} (i : Instr ι) : Bool :=
  match i.desc with
  | .call (.mk (.path ns n) _ _) [] => ns.desc == "atomic" && n.desc == "fence"
  | _ => false

partial def elabI (i : Instr Loc) : ElabM TypedInstr :=
  if isFence i then
    match i.desc with
    | .call (.mk (.path ns n) li _) _ =>
      pure (.mk (.call (.mk (.path ns n) ⟨#[], li⟩ {}) []) ⟨#[], i.info⟩ i.hints)
    | _ => fail i.info "unreachable"
  else
  match Elab.Calls.elab? callsEnv elabI i with
  | some k => k
  | none => match i.desc with
    | .get x => do
      match ← resolveVariable x with
      | .func _ => Elab.Calls.elabFuncRef callsEnv i x
      | _ => elabInstr i
    | _ => elabInstr i

partial def lowerI (i : TypedInstr) : LowerM (List TInstr) :=
  if isFence i then pure [.atomicFence] else
  match Lower.Calls.lower? lowerEnv lowerI i with
  | some k => k
  | none => match i.desc with
    | .get x => do
      match Lower.Calls.funcRef? lowerEnv (← read).info.remap (← get).locals x with
      | some r => pure [r]
      | none => lowerInstr i
    | _ => lowerInstr i

/-- `elabFunc` (same result and reachability checks), with `elabI` as dispatcher. -/
def elabF (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType l r))
  modify fun s => { s with returns := rets.toArray, reachable := true }
  let mut out := #[]
  let mut stack := #[]
  for j in body do
    let j' ← elabI j
    out := out.push j'
    if (← get).reachable then stack := stack ++ j'.info.cells
  if (← get).reachable then
    unless stack.size == results.length do
      fail l s!"the body leaves {stack.size} values, the function returns {results.length}"
    checkValues l stack rets.toArray
  return out.toList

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
  | .localGet x => "local.get " ++ showIdx x
  | .localSet x => "local.set " ++ showIdx x
  | .const (.i32 s) => "i32.const " ++ s | .const (.i64 s) => "i64.const " ++ s
  | .const (.f64 s) => "f64.const " ++ s
  | .binOp (.i32 .mul) => "i32.mul" | .unOp (.i32 .eqz) => "i32.eqz"
  | .binOp (.i32 .add) => "i32.add"
  | .call f => "call " ++ showIdx f
  | .returnCall f => "return_call " ++ showIdx f
  | .callRef t => "call_ref " ++ showIdx t
  | .returnCallRef t => "return_call_ref " ++ showIdx t
  | .callIndirect t u => s!"call_indirect {showIdx t} {showUse u}"
  | .returnCallIndirect t u => s!"return_call_indirect {showIdx t} {showUse u}"
  | .refFunc f => "ref.func " ++ showIdx f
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

/-- Elaborate and lower one function; render its locals and body. -/
def compile (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : String :=
  let ps := params.map fun (n, t) => (some (id n), t)
  match Elab.run moduleEnv (elabF ps results body) with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    let st0 : LState := params.foldl (fun s (n, _) =>
      let (w, ns) := s.ns.add n; { s with ns, locals := (n, w) :: s.locals }) {}
    match ((typed.mapM lowerI).run ⟨store, {}⟩).run st0 with
    | .ok (code, st) =>
      " ".intercalate (st.allocated.reverse.map (fun (n, t) => s!"(local ${n.getD "?"} {showTy t})")
        ++ code.flatten.map showI)
    | .error m => "lower error: " ++ m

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
-- (`let g: &ft = named; g(2)` needs Body's `let` to recurse through the shared
-- dispatcher; see the module documentation.)
#guard compile [] [.i32] [call (var "apply") [var "named", int "2"]] ==
  "ref.func $named i32.const 2 call $apply"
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

The lowering produces exactly the text type uses of the middle column. The binary
column is pinned by `reference.sh`. A Lean check of the resolved indices needs the
text resolver (T3), which is not on this stack yet.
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

In this stack, `a` needs the locals lane's holes and the memory lane's `t[i]` as a
value. Its lowering is pinned in `decompile.expected.wat`, and the check below records
that it is not yet elaborated. The `call_indirect` spellings are checked here.
-/

#guard compile [("i", .i32)] [.i32] [call (castTo (ref? "ft") (tabGet "t" (var "i"))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $t (type $ft)"
#guard compile [("i", .i32)] [.i32] [call (castTo (ref "ft") (tabGet "t" (var "i"))) [int "7"]] ==
  "i32.const 7 local.get $i call_indirect $t (type $ft)"
-- `7; t[i]; _(_);`: not elaborated yet (`t[i]` as a value, then holes).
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
  (Elab.Calls.elab? callsEnv elabI (call callee [])).isNone && !Lower.Calls.owns callee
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

#guard compile [] [] [become (path "atomic" "fence") []] == "atomic.fence return"
#guard lowerRejects [] [] [freq 34 (become (path "atomic" "fence") [])]
  "An instruction-frequency hint may only prefix a call or a control instruction"
#guard rejects [become (e (.structGet (var "g") (id "resume"))) []] "stack-switching"
#guard rejects [become (path "k" "new") [var "g"]] "stack-switching"

/-! ## Reference arguments: equal by name, nullability widening

`Env.check` compares reference types with their source locations. Here the argument's
type `&ft` comes from `named`'s registration and the parameter's from `apply`'s
signature, written at different places; they are the same type. An `&ft` is accepted
where `&?ft` is expected, not the other way round.
-/

#guard compile [] [.i32] [call (var "apply") [e (.get ⟨"named", ⟨5, 10⟩⟩), int "2"]] ==
  "ref.func $named i32.const 2 call $apply"
#guard compile [("g", ref "ft")] [.i32] [call (var "apply2") [var "g", int "2"]] ==
  "local.get $g i32.const 2 call $apply2"
#guard compile [("h", ref? "ft")] [.i32] [call (var "apply") [var "h", int "2"]] ==
  "elab error: type mismatch"

end

end Silmaril.Wasm.Wax.Full.Lower.CallsTests
