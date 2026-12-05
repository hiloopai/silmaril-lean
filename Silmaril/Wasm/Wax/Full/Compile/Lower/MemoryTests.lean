module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Memory.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Memory.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs

/-! # Tests of the memory lane, end to end

Each function of `tests/wax-full/memory/memory.wax` is elaborated (`Elab.Memory.elab?`)
and lowered (`Lower.Memory.lower?`, `lowerCast?`) to the text target. The symbolic
indices are then resolved by position and the body is encoded (`Binary.Encode`). The
bytes are compared with the reference compiler's (`wax` v0.3.0, release asset
`wax-linux-x86_64`), as printed by

```sh
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/memory/memory.wax
```

which also validates the reference binary with `wasm-tools validate --features all`.
Every memory, table and segment the fixture uses is at a nonzero index (memories
`$m0` 0, `$m1` 1, `$m64` 2, `$sm` 3; tables `$t0` 0, `$t1` 1, `$t64` 2; data `$d0` 0,
`$d1` 1; elements `$e0` 0, `$e1` 1), and cross-memory and cross-table copies name two
distinct ones, so a lowering that dropped, renumbered or swapped an index would change
the bytes.

The functions run through the shared dispatcher (`Elab.elabWith`, `Lower.lowerWith`)
with the lanes in the registry order of #7730 (control, numeric methods, memory, handlers,
direct calls), so the order of the lanes is what is tested. The core offers casts to the
lanes before its own conversion, so the fused narrow loads go through the dispatcher too.
The memories, tables and segments come from `ModuleEnv`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.MemoryTests

meta section

open Target Elab

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def flt (s : String) : Instr Loc := e (.float s)
def neg (a : Instr Loc) : Instr Loc := e (.unOp ⟨.neg, l⟩ a)
/-- `recv.meth(args)`. -/
def call (recv meth : String) (args : List (Instr Loc)) : Instr Loc :=
  e (.call (e (.structGet (get recv) (id meth))) args)
/-- A labelled immediate `name: v`. -/
def lab (name v : String) : Instr Loc := e (.labelled (id name) (int v))
def as_ (i : Instr Loc) (t : NumType) (s : Full.Signage) : Instr Loc :=
  e (.cast i (.signedtype t s false))
def fence (args : List (Instr Loc) := []) : Instr Loc :=
  e (.call (e (.path (id "atomic") (id "fence"))) args)
def tget (t : String) (i : Instr Loc) : Instr Loc := e (.arrayGet (get t) i)
def tset (t : String) (i v : Instr Loc) : Instr Loc := e (.arraySet (get t) i v)

def funcref : RefType := ⟨true, .func⟩

/-- The fixture's memories, tables and segments. -/
def menv : Memory.Env where
  memories := [("m0", .i32), ("m1", .i32), ("m64", .i64), ("sm", .i32)]
  tables := [("t0", .i32, funcref), ("t1", .i32, funcref), ("t64", .i64, funcref)]
  datas := ["d0", "d1"]
  elems := [("e0", funcref), ("e1", funcref)]

/-- The module environment of the fixture. -/
def modEnv : ModuleEnv where
  memories := menv.memories.map fun (x, a) => (x, a, none, false)
  tables := menv.tables
  datas := menv.datas
  elems := menv.elems

/-! ## The dispatcher -/

/-- The registry order of #7730: control, numeric methods, **memory**, handlers, then the
(interim) direct calls. -/
def elabLanes : List ElabLane :=
  [Elab.Control.lane, Elab.Methods.lane, Elab.Memory.lane, Elab.Handlers.lane, Elab.DirectCall.lane]
def lowerLanes : List LowerLane :=
  [Lower.Control.lane, Lower.Methods.lane, Lower.Memory.lane, Lower.Handlers.lane, Lower.DirectCall.lane]

def elabT (i : Instr Loc) : ElabM TypedInstr := Elab.elabWith { lanes := elabLanes } i
def lowerT (i : TypedInstr) : LowerM (List TInstr) := Lower.lowerWith lowerLanes i

def elabFuncT (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    bindLocal n (← fresh (.valtype (← resolveValType l t))) l
  let body' ← body.mapM elabT
  let stack := body'.foldl (fun acc j => acc ++ j.info.cells) #[]
  unless stack.size == results.length do
    fail l s!"the body leaves {stack.size} values, the function returns {results.length}"
  for (c, r) in stack.toList.zip results do
    check l c (← resolveValType l r)
  return body'

/-! ## Resolving and encoding -/

def position (names : List String) (x : TIdx) : Except String Nat :=
  match x with
  | .num n => .ok n
  | .id s => match names.idxOf? s with
    | some k => .ok k
    | none => .error s!"unresolved ${s}"

def mems := ["m0", "m1", "m64", "sm"]
def tabs := ["t0", "t1", "t64"]
def segs := ["d0", "d1"]
def elms := ["e0", "e1"]

/-- A signed decimal literal's bit pattern. -/
def litBits (s : String) : Except String Int :=
  match s.toList with
  | '-' :: r => match Memory.uint64? (String.ofList r) with
    | some n => .ok (-(n : Int)) | none => .error s
  | _ => match Memory.uint64? s with
    | some n => .ok n | none => .error s

/-- Name resolution for the instructions these tests produce (a stand-in for the T3
resolver). -/
def resolve (locals : List String) : TInstr → Except String BInstr
  | .localGet x => return .localGet (← position locals x)
  | .const (.i32 s) => return .const (.i32 (UInt32.ofInt (← litBits s)))
  | .const (.i64 s) => return .const (.i64 (UInt64.ofInt (← litBits s)))
  | .load m a t => return .load (← position mems m) a t
  | .loadS m a t w s => return .loadS (← position mems m) a t w s
  | .store m a t => return .store (← position mems m) a t
  | .storeS m a t w => return .storeS (← position mems m) a t w
  | .atomic m op a => return .atomic (← position mems m) op a
  | .atomicFence => return .atomicFence
  | .memorySize m => return .memorySize (← position mems m)
  | .memoryGrow m => return .memoryGrow (← position mems m)
  | .memoryFill m => return .memoryFill (← position mems m)
  | .memoryCopy d s => return .memoryCopy (← position mems d) (← position mems s)
  | .memoryInit m d => return .memoryInit (← position mems m) (← position segs d)
  | .dataDrop d => return .dataDrop (← position segs d)
  | .tableGet t => return .tableGet (← position tabs t)
  | .tableSet t => return .tableSet (← position tabs t)
  | .tableSize t => return .tableSize (← position tabs t)
  | .tableGrow t => return .tableGrow (← position tabs t)
  | .tableFill t => return .tableFill (← position tabs t)
  | .tableCopy d s => return .tableCopy (← position tabs d) (← position tabs s)
  | .tableInit t s => return .tableInit (← position tabs t) (← position elms s)
  | .elemDrop s => return .elemDrop (← position elms s)
  | .vecLoad m op a => return .vecLoad (← position mems m) op a
  | .vecStore m a => return .vecStore (← position mems m) a
  | .vecLoadLane m w a k => return .vecLoadLane (← position mems m) w a k
  | .vecStoreLane m w a k => return .vecStoreLane (← position mems m) w a k
  | .vecLoadSplat m w a => return .vecLoadSplat (← position mems m) w a
  | _ => .error "resolve: instruction outside these tests"

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

/-- Elaborate and lower one function. -/
def lowerFn (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : Except String (List TInstr) :=
  match Elab.run modEnv (elabFuncT params results body) with
  | .error d => .error ("elab error: " ++ d.message)
  | .ok (typed, store) =>
    let st0 : LState := params.foldl (fun s (n, _) =>
      let (w, ns) := s.ns.add n; { s with ns, locals := (n, w) :: s.locals }) {}
    match ((typed.mapM lowerT).run ⟨store, {}⟩).run st0 with
    | .ok (code, _) => .ok code.flatten
    | .error m => .error ("lower error: " ++ m)

/-- Elaborate, lower, resolve and encode one function body (no locals). -/
def compile (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : String :=
  match lowerFn params results body with
  | .error m => m
  | .ok code =>
    match code.mapM (resolve (params.map (·.1))) with
    | .error m => "resolve error: " ++ m
    | .ok bs => match Binary.run (Binary.instrs bs) with
      | .ok o => hex o.bytes.toList
      | .error m => "encode error: " ++ m

def rejected (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : Bool :=
  (compile params results body).startsWith "elab error"

def p : String × ValType := ("p", .i32)
def q : String × ValType := ("q", .i64)

/-! ## Scalar loads and stores -/

#guard compile [p] [.i32] [as_ (call "m1" "load8" [get "p", lab "offset" "7"]) .i32 .unsigned] ==
  "20002d400107"
#guard compile [p] [.i64] [as_ (call "m1" "load8" [get "p"]) .i64 .signed] == "200030400100"
#guard compile [p] [.i32] [as_ (call "m1" "load16" [get "p", lab "align" "1"]) .i32 .signed] ==
  "20002e400100"
#guard compile [p] [.i64] [as_ (call "m1" "load32" [get "p"]) .i64 .unsigned] == "200035420100"
#guard compile [p] [.i32] [call "m1" "load32" [get "p", lab "offset" "1_000"]] == "2000284201e807"
#guard compile [q] [.i64] [call "m64" "load64" [get "q", lab "offset" "0x1_0000"]] ==
  "2000294302808004"
#guard compile [p] [.f32] [call "m1" "loadf32" [get "p", lab "align" "2"]] == "20002a410100"
#guard compile [q] [.f64] [call "m64" "loadf64" [get "q", lab "offset" "8", lab "align" "4"]] ==
  "20002b420208"
#guard compile [p, ("v", .i32), ("w", .i64)] [] [
    call "m1" "store8" [get "p", get "v", lab "offset" "3"],
    call "m1" "store16" [get "p", get "w", lab "offset" "4", lab "align" "1"],
    call "m1" "store32" [get "p", get "w"],
    call "m1" "store32" [get "p", get "v"],
    call "m1" "store64" [get "p", get "w"],
    call "m1" "store8" [get "p", int "5000000000"],
    call "m1" "store16" [get "p", int "1"]] ==
  "200020013a400103200020023d400104200020023e4201002000200136420100200020023743010020004280e497d0123c400100200041013b410100"
#guard compile [q, ("x", .f32), ("y", .f64)] [] [
    call "m64" "storef32" [get "q", get "x"],
    call "m64" "storef64" [get "q", get "y", lab "offset" "4294967296"]] ==
  "2000200138420200200020023943028080808010"
-- A local shadows a memory of the same name.
#guard compile [("m1", .i32)] [.i32] [call "m0" "load32" [get "m1"]] == "2000280200"

/-! ## Bulk memory, segments and tables -/

#guard compile [p, q] [.i32] [
    call "m1" "fill" [get "p", int "7", int "3"],
    call "m1" "copy" [get "m0", get "p", int "1", int "2"],
    call "m64" "copy" [get "m0", get "q", int "1", int "2"],
    call "m0" "copy" [get "m64", get "p", get "q", int "2"],
    call "m1" "copy" [get "p", int "1", int "2"],
    call "m1" "init" [get "d1", get "p", int "0", int "1"],
    call "d1" "drop" [],
    call "m1" "grow" [int "1"]] ==
  "200041074103fc0b01200041014102fc0a0100200141014102fc0a0200200020014102fc0a0002200041014102fc0a0101200041004101fc080101fc090141014001"
#guard compile [] [.i64] [call "m64" "size" []] == "3f02"
#guard compile [("i", .i32), ("j", .i64), ("r", .ref funcref)] [.ref funcref] [
    call "t1" "fill" [get "i", get "r", int "2"],
    call "t1" "copy" [get "t0", get "i", int "0", int "1"],
    call "t64" "copy" [get "t0", get "j", int "0", int "1"],
    call "t1" "copy" [get "i", int "0", int "1"],
    call "t1" "init" [get "e1", get "i", int "0", int "0"],
    call "e1" "drop" [],
    tset "t1" (get "i") (get "r"),
    tget "t64" (get "j")] ==
  "200020024102fc1101200041004101fc0e0100200141004101fc0e0200200041004101fc0e0101200041004100fc0c0101fc0d0120002002260120012502"
#guard compile [("r", .ref funcref)] [.i32] [call "t1" "grow" [get "r", int "1"]] == "20004101fc0f01"
#guard compile [] [.i64] [call "t64" "size" []] == "fc1002"

/-! ## Atomics -/

#guard compile [p, ("v", .i32), ("w", .i64)] [.i64] [
    call "sm" "atomic_store8" [get "p", get "v"],
    call "sm" "atomic_store32" [get "p", get "w", lab "offset" "4"],
    call "sm" "atomic_store64" [get "p", get "w"],
    call "sm" "atomic_store16" [get "p", int "1"],
    fence,
    call "sm" "atomic_rmw_cmpxchg8" [get "p", get "w", int "3"]] ==
  "20002001fe1940030020002002fe1d42030420002002fe1843030020004101fe1a410300fe0300200020024203fe4c400300"
#guard compile [p] [.i32] [call "sm" "atomic_wait32" [get "p", int "0", int "1"]] ==
  "200041004201fe01420300"
#guard compile [p, ("e", .i64)] [.i32] [call "sm" "atomic_wait64" [get "p", get "e", neg (int "1")]] ==
  "20002001427ffe02430300"
#guard compile [p] [.i32] [call "sm" "atomic_notify" [get "p", int "1", lab "offset" "8", lab "align" "4"]] ==
  "20004101fe00420308"
#guard compile [p] [.i64] [as_ (call "sm" "atomic_load16" [get "p"]) .i64 .unsigned] == "2000fe15410300"
#guard compile [p] [.i32] [as_ (call "sm" "atomic_load8" [get "p"]) .i32 .unsigned] == "2000fe12400300"
#guard compile [p] [.i64] [as_ (call "sm" "atomic_load32" [get "p"]) .i64 .unsigned] == "2000fe16420300"
#guard compile [p] [.i64] [call "sm" "atomic_load64" [get "p", lab "offset" "8", lab "align" "8"]] ==
  "2000fe11430308"
#guard compile [p, ("v", .i32)] [.i32] [call "sm" "atomic_rmw_add32" [get "p", get "v"]] ==
  "20002001fe1e420300"
#guard compile [p, ("w", .i64)] [.i64] [call "sm" "atomic_rmw_or64" [get "p", get "w"]] ==
  "20002001fe34430300"
#guard compile [p, ("v", .i32)] [.i32] [call "sm" "atomic_rmw_xchg16" [get "p", get "v"]] ==
  "20002001fe44410300"
#guard compile [p, ("e", .i32), ("r", .i32)] [.i32] [
    call "sm" "atomic_rmw_cmpxchg32" [get "p", get "e", get "r"]] == "200020012002fe48420300"

/-! ## SIMD memory accesses -/

#guard compile [p, ("v", .v128)] [.v128] [
    call "m1" "storev128" [get "p", get "v", lab "offset" "16"],
    call "m1" "store16_lane" [get "p", get "v", lab "lane" "7", lab "align" "1"],
    call "m1" "load32_lane" [get "p", get "v", lab "lane" "3", lab "offset" "4"]] ==
  "20002001fd0b44011020002001fd594001000720002001fd5642010403"
#guard compile [p] [.v128] [call "m1" "load8x8_s" [get "p"]] == "2000fd01430100"
#guard compile [q] [.v128] [call "m64" "load64_splat" [get "q", lab "offset" "8"]] == "2000fd0a430208"
#guard compile [p] [.v128] [call "m1" "load32_zero" [get "p"]] == "2000fd5c420100"
#guard compile [q, ("v", .v128)] [] [call "m64" "store64_lane" [get "q", get "v", lab "lane" "1"]] ==
  "20002001fd5b43020001"
#guard compile [p] [.v128] [call "m1" "load16_splat" [get "p", lab "align" "1"]] == "2000fd08400100"

/-! ## Symbolic indices and operand order

The text-level output keeps the source names: destination before source for `copy`,
memory (table) before segment for `init`. -/

#guard match lowerFn [p] [] [call "m1" "copy" [get "m0", get "p", int "1", int "2"]] with
  | .ok [.localGet (.id "p"), .const (.i32 "1"), .const (.i32 "2"), .memoryCopy (.id "m1") (.id "m0")] => true
  | _ => false
#guard match lowerFn [p] [] [call "m1" "init" [get "d1", get "p", int "0", int "1"]] with
  | .ok [.localGet (.id "p"), .const (.i32 "0"), .const (.i32 "1"), .memoryInit (.id "m1") (.id "d1")] => true
  | _ => false
#guard match lowerFn [p] [] [call "t1" "init" [get "e1", get "p", int "0", int "1"]] with
  | .ok [.localGet (.id "p"), .const (.i32 "0"), .const (.i32 "1"), .tableInit (.id "t1") (.id "e1")] => true
  | _ => false
#guard match lowerFn [("i", .i32)] [] [call "t1" "copy" [get "t0", get "i", int "0", int "1"]] with
  | .ok [.localGet (.id "i"), .const (.i32 "0"), .const (.i32 "1"), .tableCopy (.id "t1") (.id "t0")] => true
  | _ => false
-- A 64-bit offset is kept whole.
#guard match lowerFn [q] [.i64] [call "m64" "load64" [get "q", lab "offset" "18446744073709551615"]] with
  | .ok [.localGet (.id "q"), .load (.id "m64") ⟨18446744073709551615, 8⟩ .i64] => true
  | _ => false

/-! ## Table element types

A declared reference type written in two places (different source spans) is the same
type. Subtyping between distinct heap types is the gc lane's (`Env.refSub`): without it
the lane reports it, with it the lane defers to it. -/

def sAt (k : Nat) : RefType := ⟨true, .type_ ⟨"s", ⟨k, k + 1⟩⟩⟩

def elabWith (env : Memory.Env) (params : List (String × ValType)) (body : Instr Loc) : Bool :=
  match Elab.run {} (do
      for (n, t) in params do bindLocal n (← fresh (.valtype ⟨t, none⟩)) l
      Memory.elab? env elabT body) with
  | .ok (some _, _) => true
  | _ => false

def tenv (sub : Option (RefType → RefType → Bool) := none) : Memory.Env :=
  { tables := [("ts", .i32, sAt 10), ("tf", .i32, ⟨false, .func⟩), ("tn", .i32, ⟨true, .noFunc⟩)],
    elems := [("es", sAt 20)], refSub := sub }

#guard elabWith (tenv) [("r", .ref (sAt 30))] (call "ts" "fill" [int "0", get "r", int "1"])
#guard elabWith (tenv) [] (call "ts" "init" [get "es", int "0", int "0", int "0"])
-- `&?nofunc` into `&func`'s table: nullable into non-nullable is rejected outright...
#guard !elabWith (tenv) [] (call "tf" "copy" [get "tn", int "0", int "0", int "0"])
-- ...and `&?nofunc` into `&?func` needs the gc lane's subtyping.
#guard !elabWith { tenv with tables := tenv.tables ++ [("tg", .i32, ⟨true, .func⟩)] } []
    (call "tg" "copy" [get "tn", int "0", int "0", int "0"])
#guard elabWith { tenv (some fun s d => s.typ == .noFunc && d.typ == .func) with
    tables := tenv.tables ++ [("tg", .i32, ⟨true, .func⟩)] } []
    (call "tg" "copy" [get "tn", int "0", int "0", int "0"])

/-! ## Hints

A memory-lane instruction is neither a conditional branch, a call nor a control
instruction, so upstream's `Validation.check_hints` rejects any hint on one; the
lowering reports it rather than dropping it (`tests/wax-full/memory/reject/hint-*.wax`). -/

def hinted (h : Full.Hints) : Instr Loc → Instr Loc
  | .mk d info _ => .mk d info h

def freq : Full.Hints := { freq := some ⟨1, l⟩ }
def likely : Full.Hints := { branch := some ⟨true, l⟩ }
def targets : Full.Hints := { targets := some ⟨[(id "f", 50)], l⟩ }

#guard compile [p] [.i32] [hinted freq (call "m1" "load32" [get "p"])] ==
  "lower error: An instruction-frequency hint may only prefix a call or a control instruction."
#guard compile [p] [.i32] [hinted likely (call "m1" "load32" [get "p"])] ==
  "lower error: A branch hint may only prefix a conditional branch (if, br_if, or br_on_*)."
#guard compile [p] [.i32] [hinted targets (call "m1" "load32" [get "p"])] ==
  "lower error: A call-target hint may only prefix an indirect call (call_ref or call_indirect)."
#guard (compile [] [] [hinted freq fence]).startsWith "lower error: An instruction-frequency"
#guard (compile [p] [.i64] [hinted freq (as_ (call "m1" "load8" [get "p"]) .i64 .signed)]).startsWith
  "lower error: An instruction-frequency"
#guard (compile [("i", .i32)] [.ref funcref] [hinted likely (tget "t1" (get "i"))]).startsWith
  "lower error: A branch hint"

/-! ## Lane order in the shared dispatcher

The same bodies with the memory lane registered **after** the integrator's lanes
(control, numeric methods, the interim direct calls). None of them takes a memory-lane
form, so the order does not matter yet. It will once the gc lane (#7749, which takes
every `a[i]` and array `fill`/`copy`/`init`) and the calls lane of #7746 (which takes
every method call nobody claimed) are registered: the memory lane must come before both,
as the registry order of #7730 has it. -/

def elabLanesLate : List ElabLane := Elab.lanes ++ [Elab.Memory.lane]

def elabLate (params : List (String × ValType)) (body : Instr Loc) : String :=
  match Elab.run modEnv (do
      for (n, t) in params do bindLocal n (← fresh (.valtype ⟨t, none⟩)) l
      Elab.elabWith { lanes := elabLanesLate } body) with
  | .ok _ => "ok"
  | .error d => d.message

#guard elabLate [p] (call "m1" "load32" [get "p"]) == "ok"
#guard elabLate [p] (call "t1" "size" []) == "ok"
#guard elabLate [p] (call "d1" "drop" []) == "ok"
#guard elabLate [] fence == "ok"
#guard elabLate [("i", .i32)] (tget "t1" (get "i")) == "ok"

/-! ## Rejections

Each body below is also rejected by the reference compiler (`tests/wax-full/memory/reject/`,
one file per case, checked by `tests/wax-full/memory/check.sh`). -/

-- Alignment above the natural one, not a power of two, or not exactly natural (atomic).
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", lab "align" "8"]]
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", lab "align" "3"]]
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", lab "align" "0"]]
#guard rejected [p] [.i32] [call "sm" "atomic_load32" [get "p", lab "align" "2"]]
-- Offsets: at least 2^32 on a 32-bit memory; past u64 on a 64-bit one.
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", lab "offset" "4294967296"]]
#guard rejected [q] [.i64] [call "m64" "load64" [get "q", lab "offset" "18446744073709551616"]]
-- Lanes: out of range, missing.
#guard rejected [p, ("v", .v128)] [.v128] [call "m1" "load32_lane" [get "p", get "v", lab "lane" "4"]]
#guard rejected [p, ("v", .v128)] [.v128] [call "m1" "load32_lane" [get "p", get "v"]]
-- Immediates: positional (the pre-0.3 syntax), unknown label, duplicate label, not a literal.
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", int "4"]]
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", lab "lane" "0"]]
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", lab "offset" "4", lab "offset" "8"]]
#guard rejected [p] [.i32] [call "m1" "load32" [get "p", e (.labelled (id "offset") (get "p"))]]
-- Operand types: address type, a float to a narrow store, mixed cmpxchg operands.
#guard rejected [p] [.i32] [call "m64" "load32" [get "p"]]
#guard rejected [p] [] [call "m1" "store8" [get "p", flt "1.5"]]
#guard rejected [p, ("v", .i32), ("w", .i64)] [.i64] [
    call "sm" "atomic_rmw_cmpxchg8" [get "p", get "v", get "w"]]
#guard rejected [("r", .ref funcref)] [.i32] [call "t1" "grow" [int "0", int "1"]]
-- Segments and receivers of the wrong kind; arity.
#guard rejected [p] [] [call "m1" "init" [get "e1", get "p", int "0", int "1"]]
#guard rejected [p] [] [call "t1" "init" [get "d1", get "p", int "0", int "1"]]
#guard rejected [p] [] [call "m1" "copy" [get "t0", get "p", int "1", int "2"]]
#guard rejected [p] [] [call "m1" "fill" [get "p", int "1"]]
#guard rejected [] [] [fence [int "1"]]
-- A local shadows the memory, so `m1.load32` is not a memory access.
#guard rejected [("m1", .i32)] [.i32] [call "m1" "load32" [int "0"]]
-- A bare narrow load is `i8`, not `i32`; there is no signed atomic narrow load.
#guard rejected [p] [.i32] [call "m1" "load8" [get "p"]]
#guard rejected [p] [.i32] [as_ (call "sm" "atomic_load8" [get "p"]) .i32 .signed]
#guard rejected [p] [.i32] [e (.cast (call "m1" "load8" [get "p"]) (.valtype .i32))]
#guard rejected [p] [.f32] [as_ (call "m1" "load16" [get "p"]) .f32 .signed]

end

end Silmaril.Wasm.Wax.Full.Lower.MemoryTests
