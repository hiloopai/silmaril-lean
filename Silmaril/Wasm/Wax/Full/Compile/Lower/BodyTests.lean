module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

/-! # Tests of the numeric and locals lanes, end to end

Each function is elaborated (`Elab.elabFunc`), then lowered (`Lower.lowerFunc`) to the
text target. The result is compared with the reference compiler's WAT (`wax` v0.3.0,
`-f wat`), written unfolded:

```
fn add(x: i32, y: i32) -> i32 { x + y; }
fn f() -> i64 { let a = 3; let b: i64 = 5000000000; b + 1; }
fn g(p: f32) -> f32 { let q = p * 2.5; -q; }
fn h(n: i32) -> i32 { let m = -5; m += n; let n = m <<  2; !n; }
fn k() -> i64 { 1 << 40; }
```

```
(func $add (param $x i32) (param $y i32) (result i32)
  (i32.add (local.get $x) (local.get $y)))
(func $f (result i64) (local $a i32) (local $b i64)
  (local.set $a (i32.const 3)) (local.set $b (i64.const 5000000000))
  (i64.add (local.get $b) (i64.const 1)))
(func $g (param $p f32) (result f32) (local $q f32)
  (local.set $q (f32.mul (local.get $p) (f32.const 2.5))) (f32.neg (local.get $q)))
(func $h (param $n i32) (result i32) (local $m i32) (local $n_2 i32)
  (local.set $m (i32.const -5)) (local.set $m (i32.add (local.get $m) (local.get $n)))
  (local.set $n_2 (i32.shl (local.get $m) (i32.const 2))) (i32.eqz (local.get $n_2)))
(func $k (result i64) (i64.shl (i64.const 1) (i64.const 40)))
```
-/

namespace Silmaril.Wasm.Wax.Full.Lower.BodyTests

meta section

open Target Elab

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def flt (s : String) : Instr Loc := e (.float s)
def bin (op : BinOp) (a b : Instr Loc) : Instr Loc := e (.binOp ⟨op, l⟩ a b)
def un (op : UnOp) (a : Instr Loc) : Instr Loc := e (.unOp ⟨op, l⟩ a)
def let1 (x : String) (t : Option ValType) (v : Instr Loc) : Instr Loc :=
  e (.let_ [(some (id x), t)] (some v))

/-- A WAT-like rendering of the flat instructions these lanes produce. -/
def showIdx : TIdx → String | .id s => "$" ++ s | .num n => toString n
def showI : TInstr → String
  | .localGet x => "local.get " ++ showIdx x
  | .localSet x => "local.set " ++ showIdx x
  | .localTee x => "local.tee " ++ showIdx x
  | .globalGet x => "global.get " ++ showIdx x
  | .const (.i32 s) => "i32.const " ++ s | .const (.i64 s) => "i64.const " ++ s
  | .const (.f32 s) => "f32.const " ++ s | .const (.f64 s) => "f64.const " ++ s
  | .binOp (.i32 .add) => "i32.add" | .binOp (.i64 .add) => "i64.add"
  | .binOp (.f32 .mul) => "f32.mul" | .binOp (.i32 .shl) => "i32.shl"
  | .binOp (.i64 .shl) => "i64.shl" | .binOp (.i32 .sub) => "i32.sub"
  | .unOp (.f32 .neg) => "f32.neg" | .unOp (.i32 .eqz) => "i32.eqz"
  | .binOp (.f32 .add) => "f32.add"
  | .i32WrapI64 => "i32.wrap_i64" | .i64ExtendI32 .unsigned => "i64.extend_i32_u"
  | .unOp (.i32 (.truncSat .f64 .signed)) => "i32.trunc_sat_f64_s"
  | .unOp (.i64 (.trunc .f64 .unsigned)) => "i64.trunc_f64_u"
  | .unOp (.f32 (.convert .i64 .signed)) => "f32.convert_i64_s"
  | .f64PromoteF32 => "f64.promote_f32" | .unOp (.i64 (.extendS .w32)) => "i64.extend32_s"
  | .drop => "drop" | .unreachable => "unreachable" | .return => "return"
  | .br l => "br " ++ showIdx l | .brIf l => "br_if " ++ showIdx l
  | .brTable ls d => "br_table" ++ String.join (ls.map (" " ++ showIdx ·)) ++ " " ++ showIdx d
  | .select none => "select"
  | .i64ExtendI32 .signed => "i64.extend_i32_s"
  | .binOp (.i32 (.gt .signed)) => "i32.gt_s"
  | .unOp (.f64 .sqrt) => "f64.sqrt" | .unOp (.i32 .reinterpret) => "i32.reinterpret_f32"
  | .binOp (.i64 .rotl) => "i64.rotl" | .binOp (.f32 .max) => "f32.max"
  | .unOp (.i32 .clz) => "i32.clz" | .binOp (.f64 .add) => "f64.add"
  | .call f => "call " ++ showIdx f | .returnCall f => "return_call " ++ showIdx f
  | _ => "?"

def showTy : TValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64" | _ => "?"

def showLabel (l : Option String) : String := (l.map (" $" ++ ·)).getD ""
def showBT : Option (BlockType Spelling.text) → String
  | none => ""
  | some (.valType v) => " (result " ++ showTy v ++ ")"
  | some _ => " (type …)"

/-- Nested rendering: `block $l (result t) … end`, `if … else … end`. -/
partial def showIs (is : List TInstr) : String :=
  " ".intercalate (is.map fun
    | .block l bt b => "block" ++ showLabel l ++ showBT bt ++ " " ++ showIs b ++ " end"
    | .loop l bt b => "loop" ++ showLabel l ++ showBT bt ++ " " ++ showIs b ++ " end"
    | .if l bt th el => "if" ++ showLabel l ++ showBT bt ++ " " ++ showIs th ++
        (if el.isEmpty then "" else " else " ++ showIs el) ++ " end"
    | j => showI j)
/-- Elaborate and lower one function; render its locals and body. -/
def compile (name : String) (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (env : ModuleEnv := {}) : String :=
  let sign : FuncType := ⟨params.map fun (n, t) => ⟨(some (id n), t), l⟩, results⟩
  match Elab.run env (elabFunc (params.map fun (n, t) => (some (id n), t)) results body l) with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    match lowerFunc ⟨store, {}⟩ (id name) none (some sign) typed [] with
    | .ok (.func _ _ locals code _ _) =>
      " ".intercalate (locals.map (fun (n, t) => s!"(local ${n.getD "?"} {showTy t})") ++
        (if code.isEmpty then [] else [showIs code]))
    | .ok _ => "?"
    | .error m => "lower error: " ++ m

#guard compile "add" [("x", .i32), ("y", .i32)] [.i32] [bin .add (get "x") (get "y")] ==
  "local.get $x local.get $y i32.add"

#guard compile "f" [] [.i64] [let1 "a" none (int "3"), let1 "b" (some .i64) (int "5000000000"),
    bin .add (get "b") (int "1")] ==
  "(local $a i32) (local $b i64) i32.const 3 local.set $a i64.const 5000000000 local.set $b local.get $b i64.const 1 i64.add"

#guard compile "g" [("p", .f32)] [.f32] [let1 "q" none (bin .mul (get "p") (flt "2.5")),
    un .neg (get "q")] ==
  "(local $q f32) local.get $p f32.const 2.5 f32.mul local.set $q local.get $q f32.neg"

#guard compile "h" [("n", .i32)] [.i32] [let1 "m" none (un .neg (int "5")),
    e (.set (id "m") (some ⟨.add, l⟩) (get "n")), let1 "n" none (bin .shl (get "m") (int "2")),
    un .not (get "n")] ==
  "(local $m i32) (local $n_2 i32) i32.const -5 local.set $m local.get $m local.get $n i32.add local.set $m local.get $m i32.const 2 i32.shl local.set $n_2 local.get $n_2 i32.eqz"

#guard compile "k" [] [.i64] [bin .shl (int "1") (int "40")] ==
  "i64.const 1 i64.const 40 i64.shl"

/-! Conversions, against the reference WAT:
```
fn a(x: i64) -> i32 { x as i32; }        (i32.wrap_i64 (local.get $x))
fn b(x: i32) -> i64 { x as i64_u; }      (i64.extend_i32_u (local.get $x))
fn c(x: f64) -> i32 { x as i32_s; }      (i32.trunc_sat_f64_s (local.get $x))
fn d(x: f64) -> i64 { x as i64_u_strict; } (i64.trunc_f64_u (local.get $x))
fn e(x: i64) -> f32 { x as f32_s; }      (f32.convert_i64_s (local.get $x))
fn f(x: f32) -> f64 { x as f64; }        (f64.promote_f32 (local.get $x))
fn g() -> i64 { 1 as i64; }              (i64.const 1)
fn h(x: i64) -> i64 { (x as i32) as i64_s; } (i64.extend32_s (local.get $x))
fn k() -> f32 { (3 as f32) + 1.5; }      (f32.add (f32.const 3) (f32.const 1.5))
fn m(x: i32) -> i32 { (x : i32); }       (local.get $x)
```
`fn bad(x: i32) -> i64 { x as i64; }` is rejected ("cannot be cast"). -/

def cast (v : Instr Loc) (t : CastType) : Instr Loc := e (.cast v t)
def x1 (t : ValType) (r : ValType) (c : CastType) : String := compile "x" [("x", t)] [r] [cast (get "x") c]

#guard x1 .i64 .i32 (.valtype .i32) == "local.get $x i32.wrap_i64"
#guard x1 .i32 .i64 (.signedtype .i64 .unsigned false) == "local.get $x i64.extend_i32_u"
#guard x1 .f64 .i32 (.signedtype .i32 .signed false) == "local.get $x i32.trunc_sat_f64_s"
#guard x1 .f64 .i64 (.signedtype .i64 .unsigned true) == "local.get $x i64.trunc_f64_u"
#guard x1 .i64 .f32 (.signedtype .f32 .signed false) == "local.get $x f32.convert_i64_s"
#guard x1 .f32 .f64 (.valtype .f64) == "local.get $x f64.promote_f32"
#guard compile "g" [] [.i64] [cast (int "1") (.valtype .i64)] == "i64.const 1"
#guard compile "h" [("x", .i64)] [.i64]
    [cast (cast (get "x") (.valtype .i32)) (.signedtype .i64 .signed false)] ==
  "local.get $x i64.extend32_s"
#guard compile "k" [] [.f32] [bin .add (cast (int "3") (.valtype .f32)) (flt "1.5")] ==
  "f32.const 3 f32.const 1.5 f32.add"
#guard x1 .i32 .i32 (.ascribed .i32) == "local.get $x"
#guard (x1 .i32 .i64 (.valtype .i64)).startsWith "elab error"

/-! Control, against the reference WAT (`tests` input `ctl.wax`):
```
fn a(c: i32) -> i32 { if c { 1; } else { 2; } }
fn b(c: i32) -> i64 { let x = if c { 1; } else { 2; }; x as i64_s; }
fn w(n: i32) -> i32 { let s = 0; while n { s += n; n -= 1; } s; }
fn l(n: i32) -> i32 { 'out: do { br_if 'out n; return 5; } 7; }
fn s(c: i32, x: f64, y: f64) -> f64 { c ? x : y; }
fn lp(n: i32) { loop { if n { return; } n = n - 1; } }
```
```
(func $a … (if (result i32) (local.get $c) (then (i32.const 1)) (else (i32.const 2))))
(func $b … (local $x i32) (local.set $x (if (result i32) (local.get $c) (then (i32.const 1))
  (else (i32.const 2)))) (i64.extend_i32_s (local.get $x)))
(func $w … (local $s i32) (local.set $s (i32.const 0)) (loop $loop (if (local.get $n) (then
  (local.set $s (i32.add (local.get $s) (local.get $n)))
  (local.set $n (i32.sub (local.get $n) (i32.const 1))) (br $loop)))) (local.get $s))
(func $l … (block $out (br_if $out (local.get $n)) (return (i32.const 5))) (i32.const 7))
(func $s … (select (local.get $x) (local.get $y) (local.get $c)))
(func $lp … (loop (if (local.get $n) (then (return)))
  (local.set $n (i32.sub (local.get $n) (i32.const 1)))))
```
-/

def none0 : FuncType := ⟨[], []⟩
def body (is : List (Instr Loc)) : Located (List (Instr Loc)) := ⟨is, l⟩
def ifE (c : Instr Loc) (t : List (Instr Loc)) (el : Option (List (Instr Loc))) : Instr Loc :=
  e (.if_ none none0 c (body t) (el.map body))
def setOp (x : String) (op : Option BinOp) (v : Instr Loc) : Instr Loc :=
  e (.set (id x) (op.map (⟨·, l⟩)) v)
def lab (s : String) : Label := id s

#guard compile "a" [("c", .i32)] [.i32] [ifE (get "c") [int "1"] (some [int "2"])] ==
  "local.get $c if (result i32) i32.const 1 else i32.const 2 end"
#guard compile "b" [("c", .i32)] [.i64]
    [let1 "x" none (ifE (get "c") [int "1"] (some [int "2"])),
     cast (get "x") (.signedtype .i64 .signed false)] ==
  "(local $x i32) local.get $c if (result i32) i32.const 1 else i32.const 2 end local.set $x local.get $x i64.extend_i32_s"
#guard compile "w" [("n", .i32)] [.i32]
    [let1 "s" none (int "0"),
     e (.while_ none (get "n") none (body [setOp "s" (some .add) (get "n"), setOp "n" (some .sub) (int "1")])),
     get "s"] ==
  "(local $s i32) i32.const 0 local.set $s loop $loop local.get $n if local.get $s local.get $n i32.add local.set $s local.get $n i32.const 1 i32.sub local.set $n br $loop end end local.get $s"
#guard compile "l" [("n", .i32)] [.i32]
    [e (.block (some (lab "out")) none0 (body [e (.brIf (lab "out") (get "n")), e (.return_ (some (int "5")))])),
     int "7"] ==
  "block $out local.get $n br_if $out i32.const 5 return end i32.const 7"
#guard compile "s" [("c", .i32), ("x", .f64), ("y", .f64)] [.f64] [e (.select (get "c") (get "x") (get "y"))] ==
  "local.get $x local.get $y local.get $c select"
#guard compile "lp" [("n", .i32)] []
    [e (.loop none none0 (body [ifE (get "n") [e (.return_ none)] none,
       setOp "n" none (bin .sub (get "n") (int "1"))]))] ==
  "loop local.get $n if return end local.get $n i32.const 1 i32.sub local.set $n end"

-- Control errors: branches of different types, an unknown label, a non-i32 condition.
#guard (compile "bad" [("c", .i32)] [.i32] [ifE (get "c") [int "1"] (some [flt "2.5"])]).startsWith "elab error"
#guard (compile "bad" [] [] [e (.br (lab "nowhere") none)]).startsWith "elab error"
#guard (compile "bad" [("x", .f64)] [] [ifE (get "x") [] none]).startsWith "elab error"

/-! Numeric methods and direct calls, against the reference WAT:
```
fn sq(x: f64) -> f64 { x.sqrt(); }        (f64.sqrt (local.get $x))
fn bits(x: f32) -> i32 { x.to_bits(); }   (i32.reinterpret_f32 (local.get $x))
fn r(x: i64) -> i64 { x.rotl(3); }        (i64.rotl (local.get $x) (i64.const 3))
fn mx(a: f32) -> f32 { a.max(1.5); }      (f32.max (local.get $a) (f32.const 1.5))
fn cl() -> i32 { (16).clz(); }            (i32.clz (i32.const 16))
fn useit(y: f64) -> f64 { sq(y) + 1; }    (f64.add (call $sq (local.get $y)) (f64.const 1))
fn tc(y: f64) -> f64 { become sq(y); }    (return_call $sq (local.get $y))
```
-/

def meth (r : Instr Loc) (m : String) (args : List (Instr Loc)) : Instr Loc :=
  e (.call (e (.structGet r (id m))) args)
def sqEnv : ModuleEnv := { functions := [("sq", ⟨[.f64], [.f64]⟩)] }

#guard compile "sq" [("x", .f64)] [.f64] [meth (get "x") "sqrt" []] == "local.get $x f64.sqrt"
#guard compile "bits" [("x", .f32)] [.i32] [meth (get "x") "to_bits" []] ==
  "local.get $x i32.reinterpret_f32"
#guard compile "r" [("x", .i64)] [.i64] [meth (get "x") "rotl" [int "3"]] ==
  "local.get $x i64.const 3 i64.rotl"
#guard compile "mx" [("a", .f32)] [.f32] [meth (get "a") "max" [flt "1.5"]] ==
  "local.get $a f32.const 1.5 f32.max"
#guard compile "cl" [] [.i32] [meth (int "16") "clz" []] == "i32.const 16 i32.clz"
#guard compile "useit" [("y", .f64)] [.f64] [bin .add (e (.call (get "sq") [get "y"])) (int "1")] sqEnv ==
  "local.get $y call $sq f64.const 1 f64.add"
#guard compile "tc" [("y", .f64)] [.f64] [e (.tailCall (get "sq") [get "y"])] sqEnv ==
  "local.get $y return_call $sq"

-- Wrong argument types, a float method on an integer, an unknown function.
#guard (compile "bad" [] [.f64] [e (.call (get "sq") [e (.int "1"), e (.int "2")])] sqEnv).startsWith "elab error"
#guard (compile "bad" [("x", .i32)] [.i32] [meth (get "x") "sqrt" []]).startsWith "elab error"
#guard (compile "bad" [] [] [e (.call (get "nope") [])]).startsWith "elab error"

-- Regressions from the memory lane's report (#7730): the same type index written at two
-- places is the same type (upstream: `fn h(a: &?s) -> &?s { a; }` lowers to
-- `(local.get $a)`), and digit separators are kept in constants.
#guard compile "h" [("a", .ref ⟨true, .type_ ⟨"s", ⟨33, 34⟩⟩⟩)]
    [.ref ⟨true, .type_ ⟨"s", ⟨42, 43⟩⟩⟩] [get "a"] == "local.get $a"
#guard compile "f" [] [.i32] [int "1_000"] == "i32.const 1_000"
#guard compile "g" [] [.i32] [un .neg (int "1_000")] == "i32.const -1_000"

/-! Corpus cases (`tests/wax-full/cases/control`), against `wax` v0.3.0:
* `'b: do i32 { _ = br_if 'b (100, a >s 10); a; }` delivers `100` and keeps it when
  not taken: `block $b (result i32) i32.const 100 … br_if $b drop local.get $a end`.
* `loop { return n; }` as a function's value is `loop (result i32)`: the end of a
  block that no branch leaves takes the function's results.
* `let x;` with neither type nor initializer is rejected. Upstream crashes on it; the
  intended outcome is a rejection. -/

#guard compile "z" [("a", .i32)] [.i32]
    [e (.block (some (lab "b")) ⟨[], [.i32]⟩ (body [
      e (.let_ [(none, none)] (some (e (.brIf (lab "b")
        (e (.sequence [int "100", bin (.gt (some .signed)) (get "a") (int "10")])))))),
      get "a"]))] ==
  "block $b (result i32) i32.const 100 local.get $a i32.const 10 i32.gt_s br_if $b drop local.get $a end"
#guard compile "r" [("n", .i32)] [.i32] [e (.loop none none0 (body [e (.return_ (some (get "n")))]))] ==
  "loop (result i32) local.get $n return end"
#guard (compile "u" [] [.i32] [e (.let_ [(some (id "x"), none)] none), int "0"]).startsWith "elab error"

-- Literal classification: `3000000000` is still a number (it fits u32), a literal past
-- u32 is a large integer, and `1e39` does not fit f32.
#guard Literal.intType "3000000000" == .number && Literal.intType "5000000000" == .largeInt
#guard Literal.floatType "3.4e38" == .float && Literal.floatType "1e39" == .valtype f64
#guard Literal.floatType "0x1.fffffep127" == .float && Literal.floatType "0x1p128" == .valtype f64

-- Type errors are reported, not lowered.
#guard (compile "bad" [] [.i32] [bin .add (int "1") (flt "1.5")]).startsWith "elab error"
#guard (compile "bad" [] [.i32] [bin .and (flt "1.5") (int "1")]).startsWith "elab error"
#guard (compile "bad" [] [.i32] [let1 "x" (some .i64) (int "1"), get "x"]).startsWith "elab error"
#guard (compile "bad" [] [] [int "1"]).startsWith "elab error"
#guard (compile "bad" [] [.i32] [get "nope"]).startsWith "elab error"
-- Holes take the values earlier statements left, the first hole the deepest
-- (`locals-globals/holes`: `a; b; _ - _;`).
def hole : Instr Loc := e .hole
#guard compile "f" [("a", .i32), ("b", .i32)] [.i32] [get "a", get "b", bin .sub hole hole] ==
  "local.get $a local.get $b i32.sub"
-- An instruction emitted before a hole would sit above its value.
#guard compile "f" [("a", .i32), ("b", .i32)] [.i32] [get "a", bin .sub (get "b") hole] ==
  "elab error: This expression occurs before a hole `_`."
#guard compile "f" [] [.i32] [bin .add hole (int "1")] ==
  "elab error: Expecting 1 value(s) from the stack, but there are 0."
-- A compound assignment `x op= e` reads `x` before `e` (upstream types it as
-- `BinOp (op, Get x, e)`), so a hole in `e` would take the value below that read
-- (`x -= _` computing `_ - x`): rejected at the target, as the reference does
-- (`locals-globals/reject_compound_hole*`). Nested and ascribed holes alike.
#guard compile "f" [("x", .i32)] [.i32] [int "7", setOp "x" (some .sub) hole, get "x"] ==
  "elab error: This expression occurs before a hole `_`."
#guard compile "f" [("x", .i32)] [.i32] [int "7", setOp "x" (some .mul) (bin .add hole (int "1")), get "x"] ==
  "elab error: This expression occurs before a hole `_`."
#guard compile "f" [("x", .i32)] [.i32]
    [int "7", setOp "x" (some .shl) (e (.cast hole (.ascribed .i32))), get "x"] ==
  "elab error: This expression occurs before a hole `_`."
-- Even with no value before it: the read is emitted before the hole either way.
#guard compile "f" [("x", .i32)] [.i32] [setOp "x" (some .sub) hole, get "x"] ==
  "elab error: This expression occurs before a hole `_`."
-- The read is reported at the target identifier, before the hole's events.
#guard Elab.beforeHole (e (.set ⟨"x", ⟨5, 6⟩⟩ (some ⟨.sub, l⟩) hole)) == some ⟨5, 6⟩
#guard Elab.holeEvents (e (.set ⟨"x", ⟨5, 6⟩⟩ (some ⟨.sub, l⟩) hole)) ==
  [(false, ⟨5, 6⟩), (true, l), (false, l)]
-- A plain assignment reads nothing first: its hole is permissible, ascribed or not.
#guard compile "f" [("x", .i32)] [.i32] [int "7", setOp "x" none hole, get "x"] ==
  "i32.const 7 local.set $x local.get $x"
#guard compile "f" [("x", .i32)] [.i32]
    [int "7", setOp "x" none (e (.cast hole (.ascribed .i32))), get "x"] ==
  "i32.const 7 local.set $x local.get $x"
#guard compile "f" [("x", .i32)] [.i32] [int "7", setOp "x" none (bin .sub hole (get "x")), get "x"] ==
  "i32.const 7 local.get $x i32.sub local.set $x local.get $x"
-- A hole-free compound assignment is unchanged.
#guard compile "f" [("x", .i32)] [.i32] [setOp "x" (some .sub) (int "5"), get "x"] ==
  "local.get $x i32.const 5 i32.sub local.set $x local.get $x"
-- Holes inside a block on the right-hand side are that block's own (`holeEvents` does not
-- descend into it): they take values pushed inside it, so the target read before the block
-- is not out of order (`locals-globals/compound_hole_block`, as the reference accepts).
#guard compile "f" [("x", .i32)] [.i32]
    [setOp "x" (some .add) (e (.block none ⟨[], [.i32]⟩ (body [int "1", bin .add hole (int "2")]))), get "x"] ==
  "local.get $x block (result i32) i32.const 1 i32.const 2 i32.add end i32.add local.set $x local.get $x"
-- After `unreachable` the stack is polymorphic: a hole takes a fresh value.
#guard (compile "f" [] [.i32] [e .unreachable, bin .mul hole (int "2")]).startsWith "unreachable"
-- A block with parameters takes them off the stack (`control/block_params`).
-- (`showI` prints the block's type use as `(type …)` and `i32.mul` as `?`.)
#guard compile "f" [("a", .i32), ("b", .i32)] [.i32]
    [get "a", get "b", e (.block none ⟨[⟨(none, .i32), l⟩, ⟨(none, .i32), l⟩], [.i32]⟩ ⟨[bin .add hole hole], l⟩),
     bin .mul hole (int "2")] ==
  "local.get $a local.get $b block (type …) i32.add end i32.const 2 ?"

-- `br_table` (`control/br_table`): the last label is the default; every target takes
-- the same values, checked against the first declared target's arity.
def blkL (n : String) (rs : List ValType) (b : List (Instr Loc)) : Instr Loc :=
  e (.block (some (lab n)) ⟨[], rs⟩ (body b))
#guard compile "t" [("i", .i32)] []
    [blkL "c" [] [blkL "b" [] [blkL "a" [] [e (.brTable [lab "a", lab "b", lab "a", lab "c"] (get "i"))]]]] ==
  "block $c block $b block $a local.get $i br_table $a $b $a $c end end end"
#guard compile "t" [("i", .i32)] [.i32]
    [blkL "v" [.i32] [blkL "w" [.f64] [e (.brTable [lab "v", lab "w"] (e (.sequence [int "5", get "i"])))], int "7"]] ==
  "elab error: type mismatch"
#guard compile "t" [("i", .i32)] [.i32]
    [blkL "v" [.i32] [blkL "w" [.i32, .i32] [e (.brTable [lab "v", lab "w"] (e (.sequence [int "5", get "i"])))], int "7"]] ==
  "elab error: This branch target expects 2 value(s), while branch target 'v' expects 1 value(s)."

-- `dispatch` is the nested blocks of `lower_dispatch`: the first arm innermost, each
-- block followed by the arm it names (`control/dispatch`).
#guard compile "d" [("x", .i32)] []
    [e (.dispatch (get "x") [lab "z", lab "o"] (lab "z") [(id "o", body []), (id "z", body [])])] ==
  "block $z block $o local.get $x br_table $z $o $z end end"
#guard (compile "d" [("x", .i32)] []
    [e (.dispatch (get "x") [] (lab "z") [(id "z", body []), (id "z", body [])])]).startsWith
  "elab error: The dispatch arm 'z' is defined twice."
#guard (compile "d" [] [] [int "1", e (.dispatch hole [] (lab "z") [(id "z", body [])])]) ==
  "elab error: A hole `_` cannot be used as a dispatch index."

-- `match` labels (`fresh_match_labels`): `arm`, `arm_1`, …, `default`, bumped past those
-- in use.
#guard Control.freshMatchLabels [] 4 == ["arm", "arm_1", "arm_2", "arm_3", "default"]
#guard Control.freshMatchLabels ["arm", "default"] 2 == ["arm1", "arm_1", "default1"]

-- A statement-level `#[if]` left open is elaborated (each branch in turn) and lowered to
-- `Instr.ifAnnotation`; branches leaving stacks of different heights are reported.
#guard !(compile "c" [] [] [e (.ifAnnotation (.var ⟨"d", l⟩) (body [e .nop]) none)]).startsWith "elab error"
#guard compile "c" [] [] [e (.ifAnnotation (.var ⟨"d", l⟩) (body [int "1"]) none)] ==
  "elab error: not lowered yet: the branches of a conditional statement leave stacks of different heights (module lane)"

end

end Silmaril.Wasm.Wax.Full.Lower.BodyTests
