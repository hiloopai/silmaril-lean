module

import Silmaril.Wasm.Wax.Full.Elab.Handlers.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Elab.Handlers.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

/-! # Tests of the handlers lane, end to end

Each function is elaborated, then lowered to the text target, and printed as unfolded
WAT. The result is compared line by line with the output of the reference compiler. The
fixture is `tests/wax-full/handlers/handlers.wax`, and `tests/wax-full/handlers/check.sh`
regenerates `handlers.wat` with `wax` v0.3.0 (`--validate -f wat --unfold`). Each
`golden` string below is that file's text for one function, indentation removed.

The tests run on the shared dispatcher: `Elab.elabFuncWith` and `Lower.lowerFuncWith`,
with `Handlers.lane` registered in front of the published lanes (`Elab.lanes`,
`Lower.lanes`: control and calls). So `do` blocks, `br` and block-result inference are
the control lane's, and handler constructs nest under any construct the dispatcher
recurses through.

The rejected bodies are the 26 bodies of `tests/wax-full/handlers/rejects.txt` (the 26th is tested with the operands), each of
which the reference compiler rejects too. The last block of tests checks that what the
lane does not implement is reported as such.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.HandlersTests

meta section

open Target Elab

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def ref (x : String) : ValType := .ref ⟨false, .type_ (id x)⟩
def nref (x : String) : ValType := .ref ⟨true, .type_ (id x)⟩
def exn : ValType := .ref ⟨false, .exn⟩
def nexn : ValType := .ref ⟨true, .exn⟩
def ft (rs : List ValType) : FuncType := ⟨[], rs⟩
def blk (b : List (Instr Loc)) : Located (List (Instr Loc)) := ⟨b, l⟩
/-- `'lab: do T { … }`. -/
def do_ (lab : Option String) (rs : List ValType) (b : List (Instr Loc)) : Instr Loc :=
  e (.block (lab.map id) (ft rs) (blk b))
def throw (t : String) (args : List (Instr Loc)) : Instr Loc := e (.throw (id t) args)
/-- `recv.m(args)`. -/
def meth (recv : Instr Loc) (m : String) (args : List (Instr Loc)) : Instr Loc :=
  e (.call (e (.structGet recv (id m))) args)
/-- `ns::m(args)`. -/
def path (ns m : String) (args : List (Instr Loc)) : Instr Loc :=
  e (.call (e (.path (id ns) (id m))) args)
def on (i : Instr Loc) (hs : List OnClause) : Instr Loc := e (.on i hs)
def tryT (lab : Option String) (rs : List ValType) (b : List (Instr Loc)) (cs : List Catch) :
    Instr Loc :=
  e (.tryTable (lab.map id) (ft rs) cs (blk b))
def arm (tag : Option String) (isRef : Bool) (b : List (Instr Loc)) : TryCatchArm Loc :=
  .mk (tag.map id) isRef [] (blk b)

def sig (ps rs : List ValType) : FuncSig := ⟨ps, rs⟩

def fnT (ps rs : List ValType) : SubType := ⟨.func ⟨ps.map fun t => ⟨(none, t), l⟩, rs⟩, none, true, none, none⟩
def contT (f : String) : SubType := ⟨.cont (id f), none, true, none, none⟩
def tagT (ps rs : List ValType) : FuncType := ⟨ps.map fun t => ⟨(none, t), l⟩, rs⟩

/-- The module environment of the fixture (`handlers.wax`, first 12 lines), as the module
driver fills it: types in source order, tags. -/
def menv : ModuleEnv where
  types := [("ft0", fnT [] [.i32]), ("k0", contT "ft0"), ("ft1", fnT [.i32] [.i32]),
    ("k1", contT "ft1"), ("fsw", fnT [ref "k2"] [.i32]), ("k2", contT "fsw")]
  tags := [("yield", tagT [.i32] [.i32]), ("myexn", tagT [.i32] []), ("e0", tagT [] []),
    ("sw", tagT [] [.i32])]

/-- The lane's view of it. -/
def henv : Handlers.Env := Handlers.Env.ofModule menv

/-- The registered lanes (`Elab.Registry`, `Lower.Registry`), where the handlers lane sits
after control and the method lanes and before the calls slot. Only the reference relation
varies between tests. -/
def elabCfg (refSub : Option (RefType → RefType → Bool) := none) (noGC : Bool := false) :
    Elab.Config :=
  { Elab.config with
    refs := if noGC then {} else Elab.config.refs
    checked := Elab.config.checked
    lanes := Elab.config.lanes.map fun ln => if ln.name == "handlers" then Handlers.laneWith refSub else ln }
def lowerLanes : List LowerLane := Lower.lanes

/-! ## A WAT printer for the instructions these tests produce -/

def showIdx : TIdx → String | .id s => "$" ++ s | .num n => toString n
def showHeap : Target.HeapType TIdx → String
  | .exn => "exn" | .cont => "cont" | .type x => showIdx x | .exact x => "(exact " ++ showIdx x ++ ")"
  | _ => "?"
def showVT : TValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"
  | .ref ⟨true, .exn⟩ => "exnref" | .ref ⟨true, .cont⟩ => "contref"
  | .ref ⟨n, h⟩ => "(ref " ++ (if n then "null " else "") ++ showHeap h ++ ")"
  | _ => "?"
def showBT : Option (BlockType Spelling.text) → String
  | none => ""
  | some (.valType t) => " (result " ++ showVT t ++ ")"
  | some (.typeUse (_, some f)) =>
    (if f.params.isEmpty then "" else " (param " ++ " ".intercalate (f.params.toList.map (showVT ·.2)) ++ ")") ++
    (if f.results.isEmpty then "" else " (result " ++ " ".intercalate (f.results.toList.map showVT) ++ ")")
  | _ => " ?"
def lbl : Option String → String | some s => " $" ++ s | none => ""
def showCatch : Target.Catch Spelling.text → String
  | .catch t x => s!"(catch {showIdx t} {showIdx x})"
  | .catchRef t x => s!"(catch_ref {showIdx t} {showIdx x})"
  | .catchAll x => s!"(catch_all {showIdx x})"
  | .catchAllRef x => s!"(catch_all_ref {showIdx x})"
def showOn : Target.OnClause Spelling.text → String
  | .onLabel t x => s!" (on {showIdx t} {showIdx x})"
  | .onSwitch t => s!" (on {showIdx t} switch)"

partial def lines : TInstr → List String
  | .block lb t b => ("block" ++ lbl lb ++ showBT t) :: b.flatMap lines ++ ["end"]
  | .tryTable lb t cs b =>
    ("try_table" ++ lbl lb ++ showBT t) :: cs.map showCatch ++ b.flatMap lines ++ ["end"]
  | .try lb t b cs ca =>
    ("try" ++ lbl lb ++ showBT t) :: b.flatMap lines ++
      cs.flatMap (fun (x, h) => ("catch " ++ showIdx x) :: h.flatMap lines) ++
      ((ca.map fun h => "catch_all" :: h.flatMap lines).getD []) ++ ["end"]
  | .throw t => ["throw " ++ showIdx t]
  | .throwRef => ["throw_ref"]
  | .return => ["return"]
  | .br x => ["br " ++ showIdx x]
  | .contNew t => ["cont.new " ++ showIdx t]
  | .contBind a b => [s!"cont.bind {showIdx a} {showIdx b}"]
  | .suspend t => ["suspend " ++ showIdx t]
  | .resume t hs => ["resume " ++ showIdx t ++ String.join (hs.map showOn)]
  | .resumeThrow t x hs => [s!"resume_throw {showIdx t} {showIdx x}" ++ String.join (hs.map showOn)]
  | .resumeThrowRef t hs => ["resume_throw_ref " ++ showIdx t ++ String.join (hs.map showOn)]
  | .switch t x => [s!"switch {showIdx t} {showIdx x}"]
  | .localGet x => ["local.get " ++ showIdx x]
  | .localSet x => ["local.set " ++ showIdx x]
  | .binOp (.i32 .add) => ["i32.add"]
  | .const (.i32 s) => ["i32.const " ++ s]
  | _ => ["?"]

/-- Elaborate and lower one function with the shared dispatcher (`Elab.elabFuncWith`,
`Lower.lowerFuncWith`), and print it as upstream does (unfolded). -/
def compile (name : String) (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (mod : ModuleEnv := menv)
    (refSub : Option (RefType → RefType → Bool) := none) (label : Option String := none)
    (noGC : Bool := false) : String :=
  let ps : List (Option Ident × ValType) := params.map fun (n, t) => (some (id n), t)
  match Elab.run mod (Elab.elabFuncWith (elabCfg refSub noGC) ps results body l (label.map id)) with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    let sign : FuncType := ⟨ps.map (⟨·, l⟩), results⟩
    match Lower.lowerFuncWith lowerLanes ⟨store, {}⟩ (id name) none (some sign) typed []
        (label.map id) with
    | .error m => "lower error: " ++ m
    | .ok (.func _ _ locals code _ _) =>
      let ps := String.join (params.map fun (n, t) => s!" (param ${n} {showVT (valType _root_.id t)})")
      let rs := if results.isEmpty then "" else
        " (result " ++ " ".intercalate (results.map (showVT ∘ valType _root_.id)) ++ ")"
      let ls := locals.map fun (n, t) => s!"(local ${n.getD "?"} {showVT t})"
      "\n".intercalate ((s!"(func ${name}" ++ ps ++ rs) :: ls ++ code.flatMap lines ++ [")"])
    | .ok _ => "lower error: not a function"

/-- The reference text with its indentation removed. -/
def golden (s : String) : String :=
  "\n".intercalate ((s.trimAscii.toString.splitOn "\n").map fun x => x.trimAscii.toString)

def elabError (r : String) : Bool := r.startsWith "elab error"

/-! ## Accepted functions, against the reference compiler -/

#guard compile "t_suspend" [("x", .i32)] [.i32]
    [e (.suspend (id "yield") [get "x"])] == golden "
(func $t_suspend (param $x i32) (result i32)
  local.get $x
  suspend $yield
)"

#guard compile "t_new" [("f", ref "ft1")] [ref "k1"]
    [path "k1" "new" [get "f"]] == golden "
(func $t_new (param $f (ref $ft1)) (result (ref $k1))
  local.get $f
  cont.new $k1
)"

#guard compile "t_bind" [("c", ref "k1")] [ref "k0"]
    [path "k0" "bind" [int "7", get "c"]] == golden "
(func $t_bind (param $c (ref $k1)) (result (ref $k0))
  i32.const 7
  local.get $c
  cont.bind $k1 $k0
)"

#guard compile "t_resume" [("c", ref "k0")] [.i32]
    [meth (get "c") "resume" []] == golden "
(func $t_resume (param $c (ref $k0)) (result i32)
  local.get $c
  resume $k0
)"

#guard compile "t_resume_args" [("c", ref "k1"), ("x", .i32)] [.i32]
    [meth (get "c") "resume" [get "x"]] == golden "
(func $t_resume_args (param $c (ref $k1)) (param $x i32) (result i32)
  local.get $x
  local.get $c
  resume $k1
)"

#guard compile "t_resume_throw" [("c", ref "k0")] [.i32]
    [meth (get "c") "resume_throw" [e (.call (get "myexn") [int "8"])]] == golden "
(func $t_resume_throw (param $c (ref $k0)) (result i32)
  i32.const 8
  local.get $c
  resume_throw $k0 $myexn
)"

#guard compile "t_resume_throw_ref" [("c", ref "k0"), ("e", nexn)] [.i32]
    [meth (get "c") "resume_throw_ref" [get "e"]] == golden "
(func $t_resume_throw_ref (param $c (ref $k0)) (param $e exnref) (result i32)
  local.get $e
  local.get $c
  resume_throw_ref $k0
)"

#guard compile "t_on" [("c", ref "k0")] [.i32, ref "k1"]
    [do_ (some "h") [.i32, ref "k1"] [on (meth (get "c") "resume" []) [.onLabel (id "yield") (id "h"), .onSwitch (id "sw")], throw "e0" []]] == golden "
(func $t_on (param $c (ref $k0)) (result i32 (ref $k1))
  block $h (result i32 (ref $k1))
    local.get $c
    resume $k0 (on $yield $h) (on $sw switch)
    throw $e0
  end
)"

#guard compile "t_switch" [("c", ref "k2")] [ref "k2"]
    [meth (get "c") "switch" [e (.labelled (id "tag") (get "sw"))]] == golden "
(func $t_switch (param $c (ref $k2)) (result (ref $k2))
  local.get $c
  switch $k2 $sw
)"

#guard compile "t_throw" [("x", .i32)] []
    [throw "myexn" [get "x"]] == golden "
(func $t_throw (param $x i32)
  local.get $x
  throw $myexn
)"

#guard compile "t_rethrow" [("e", exn)] []
    [e (.throwRef (get "e"))] == golden "
(func $t_rethrow (param $e (ref exn))
  local.get $e
  throw_ref
)"

#guard compile "t_try" [("x", .i32)] [.i32]
    [do_ (some "h") [.i32] [tryT none [] [throw "myexn" [get "x"]] [.catch (id "myexn") (id "h")], int "0"]] == golden "
(func $t_try (param $x i32) (result i32)
  block $h (result i32)
    try_table
      (catch $myexn $h)
      local.get $x
      throw $myexn
    end
    i32.const 0
  end
)"

#guard compile "t_try_ref" [("x", .i32)] [.i32, exn]
    [do_ (some "h") [.i32, exn] [tryT none [] [throw "myexn" [get "x"]] [.catchRef (id "myexn") (id "h")], throw "e0" []]] == golden "
(func $t_try_ref (param $x i32) (result i32 (ref exn))
  block $h (result i32 (ref exn))
    try_table
      (catch_ref $myexn $h)
      local.get $x
      throw $myexn
    end
    throw $e0
  end
)"

#guard compile "t_try_all" [("x", .i32)] [.i32]
    [do_ (some "h") [] [tryT none [.i32] [get "x"] [.catch (id "e0") (id "h"), .catchAll (id "h")], throw "e0" []], int "1"] == golden "
(func $t_try_all (param $x i32) (result i32)
  block $h
    try_table (result i32)
      (catch $e0 $h)
      (catch_all $h)
      local.get $x
    end
    throw $e0
  end
  i32.const 1
)"

#guard compile "t_try_all_ref" [] [exn]
    [do_ (some "h") [exn] [tryT none [] [throw "e0" []] [.catchAllRef (id "h")], throw "e0" []]] == golden "
(func $t_try_all_ref (result (ref exn))
  block $h (result (ref exn))
    try_table
      (catch_all_ref $h)
      throw $e0
    end
    throw $e0
  end
)"

#guard compile "t_legacy" [("k", .i32)] [.i32]
    [e (.try_ none (ft [.i32]) (blk [get "k"]) [(id "e0", blk [int "1"])] (some (blk [int "0"])))] == golden "
(func $t_legacy (param $k i32) (result i32)
  try (result i32)
    local.get $k
  catch $e0
    i32.const 1
  catch_all
    i32.const 0
  end
)"

#guard compile "t_struct" [("k", .i32)] [.i32]
    [e (.tryCatch none (ft [.i32]) (blk [get "k"]) [arm (some "e0") false [int "0"], arm (some "myexn") false []])] == golden "
(func $t_struct (param $k i32) (result i32)
  block $join (result i32)
    block $catch_1 (result i32)
      block $catch
        try_table (result i32)
          (catch $e0 $catch)
          (catch $myexn $catch_1)
          local.get $k
        end
        br $join
      end
      i32.const 0
    end
  end
)"

/-! ## Rejected bodies

Numbered as in `tests/wax-full/handlers/rejects.txt`; the reference compiler rejects each. -/

-- 1. A `try_table`'s catches are resolved outside it: its own label is not in scope.
#guard elabError <| compile "a" [] [.i32]
  [do_ (some "h") [.i32] [tryT (some "t") [.i32] [int "0"] [.catch (id "e0") (id "t")]]]
-- 2–4. `throw` operands: count and type.
#guard elabError <| compile "a" [] [] [throw "myexn" []]
#guard elabError <| compile "a" [] [] [throw "myexn" [int "1", int "2"]]
#guard compile "a" [("x", .i64)] [] [throw "myexn" [get "x"]] ==
  "elab error: This expression has type 'i64' but is expected to have type 'i32'."
-- 5. A catch delivers more values than its target takes.
#guard elabError <| compile "a" [] []
  [do_ (some "h") [] [tryT none [] [e .nop] [.catch (id "myexn") (id "h")]]]
-- 6. A tag with results is not an exception.
#guard elabError <| compile "a" [] [] [throw "yield" [int "1"]]
-- 7. `on` is only accepted on the resume family.
#guard elabError <| compile "a" [("x", .i32)] [.i32]
  [on (e (.binOp ⟨.add, l⟩ (get "x") (int "1"))) [.onSwitch (id "sw")]]
-- 8. An abstract `&?cont` receiver cannot supply the type immediate.
#guard elabError <| compile "a" [("c", .ref ⟨true, .cont⟩)] [.i32] [meth (get "c") "resume" []]
-- 9. `switch` needs its tag.
#guard elabError <| compile "a" [("c", ref "k0")] [.i32] [meth (get "c") "switch" []]
-- 10. `resume_throw` takes its tag call-style.
#guard elabError <| compile "a" [("c", ref "k0"), ("x", .i32)] [.i32]
  [meth (get "c") "resume_throw" [get "x"]]
-- 11. `k1::bind` from `k0`: the result would take more parameters.
#guard elabError <| compile "a" [("c", ref "k0")] [ref "k1"] [path "k1" "bind" [get "c"]]
-- 12. A handler label must take the tag's parameters and a continuation.
#guard elabError <| compile "a" [("c", ref "k0")] [.i32]
  [do_ (some "h") [.i32] [on (meth (get "c") "resume" []) [.onLabel (id "yield") (id "h")]]]
-- 13. A `switch` handler's tag takes no parameters.
#guard elabError <| compile "a" [("c", ref "k0")] [.i32]
  [on (meth (get "c") "resume" []) [.onSwitch (id "myexn")]]
-- 14. Structured `try`: arm `k`'s completion must be arm `k+1`'s entry.
#guard elabError <| compile "a" [("k", .i32)] [.i32]
  [e (.tryCatch none (ft [.i32]) (blk [get "k"]) [arm (some "myexn") false [], arm (some "e0") false [int "0"]])]
-- 15. A legacy handler must produce the try's result.
#guard elabError <| compile "a" [("k", .i32)] [.i32]
  [e (.try_ none (ft [.i32]) (blk [get "k"]) [(id "e0", blk [])] none)]
-- 16. `throw_ref` takes an `exnref`.
#guard elabError <| compile "a" [("x", .i32)] [] [e (.throwRef (get "x"))]
-- 17. `k1::` has only `new` and `bind`.
#guard elabError <| compile "a" [("c", ref "k1")] [ref "k1"] [path "k1" "renew" [get "c"]]
-- 18. A resume takes the continuation's parameters.
#guard elabError <| compile "a" [("c", ref "k1")] [.i32] [meth (get "c") "resume" []]
-- 19. `catch_all` delivers nothing; the target expects `&exn`.
#guard elabError <| compile "a" [] [exn]
  [do_ (some "h") [exn] [tryT none [] [throw "e0" []] [.catchAll (id "h")], throw "e0" []]]
-- 20–22. Unbound tag and labels.
#guard elabError <| compile "a" [] [] [throw "nope" []]
#guard elabError <| compile "a" [] [] [do_ (some "h") [] [tryT none [] [e .nop] [.catch (id "e0") (id "nope")]]]
#guard elabError <| compile "a" [("c", ref "k0")] [.i32]
  [on (meth (get "c") "resume" []) [.onLabel (id "sw") (id "nope")]]
-- 23. `cont.new` needs a reference to the continuation's function type (reported as a gc-lane gap, see below).
#guard elabError <| compile "a" [("f", ref "ft0")] [ref "k1"] [path "k1" "new" [get "f"]]
-- 24. The `switch` tag must take no parameters and match both continuations.
#guard elabError <| compile "a" [("c", ref "k2")] [ref "k2"]
  [meth (get "c") "switch" [e (.labelled (id "tag") (get "yield"))]]
-- 25. A structured `try` arm cannot catch a tag with results.
#guard elabError <| compile "a" [] [] [e (.tryCatch none (ft []) (blk [e .nop]) [arm (some "yield") false []])]

/-! ## Decompiler-facing: every catch and handler kind survives Wasm → Wax → Wasm

`tests/wax-full/handlers/decompile/kinds.wat` uses each kind once: `catch`, `catch_ref`,
`catch_all`, `catch_all_ref`, legacy `try` with a `catch` and a `catch_all`, `throw_ref`,
and `resume`, `resume_throw` and `resume_throw_ref` with `on t -> 'l` and
`on t -> switch` handlers. The reference decompiler (`wax kinds.wat -f wax`) gives
`kinds.wax`. Each function below is that Wax, built as an AST in the same shape: results
are omitted where the decompiler omits them, so `do` blocks and the legacy `try` infer
them. The lane compiles each one back to exactly the original WAT. The one name change is
upstream's: `catch` is a keyword, so the function is renamed `catch_2`.
`tests/wax-full/handlers/check.sh` regenerates both files and diffs them. -/

#guard compile "catch_2" [("x", .i32)] [.i32]
    [do_ (some "h") [] [tryT none [] [throw "myexn" [get "x"]] [.catch (id "myexn") (id "h")], int "0"]] == golden "
(func $catch_2 (param $x i32) (result i32)
  block $h (result i32)
    try_table
      (catch $myexn $h)
      local.get $x
      throw $myexn
    end
    i32.const 0
  end
)"

#guard compile "catch_ref" [("x", .i32)] [.i32, exn]
    [do_ (some "h") [.i32, exn] [tryT none [] [throw "myexn" [get "x"]] [.catchRef (id "myexn") (id "h")], throw "e0" []]] == golden "
(func $catch_ref (param $x i32) (result i32 (ref exn))
  block $h (result i32 (ref exn))
    try_table
      (catch_ref $myexn $h)
      local.get $x
      throw $myexn
    end
    throw $e0
  end
)"

#guard compile "catch_all" [("x", .i32)] [.i32]
    [do_ (some "h") [] [tryT none [] [throw "e0" []] [.catchAll (id "h")], throw "e0" []], int "1"] == golden "
(func $catch_all (param $x i32) (result i32)
  block $h
    try_table
      (catch_all $h)
      throw $e0
    end
    throw $e0
  end
  i32.const 1
)"

#guard compile "catch_all_ref" [] [exn]
    [do_ (some "h") [] [tryT none [] [throw "e0" []] [.catchAllRef (id "h")], throw "e0" []]] == golden "
(func $catch_all_ref (result (ref exn))
  block $h (result (ref exn))
    try_table
      (catch_all_ref $h)
      throw $e0
    end
    throw $e0
  end
)"

#guard compile "legacy" [("k", .i32)] [.i32]
    [e (.try_ none (ft []) (blk [get "k"]) [(id "myexn", blk []), (id "e0", blk [int "1"])] (some (blk [int "0"])))] == golden "
(func $legacy (param $k i32) (result i32)
  try (result i32)
    local.get $k
  catch $myexn
  catch $e0
    i32.const 1
  catch_all
    i32.const 0
  end
)"

#guard compile "rethrow" [("e", exn)] []
    [e (.throwRef (get "e"))] == golden "
(func $rethrow (param $e (ref exn))
  local.get $e
  throw_ref
)"

#guard compile "on_label" [("c", ref "k0")] [.i32, ref "k1"]
    [do_ (some "h") [.i32, ref "k1"] [on (meth (get "c") "resume" []) [.onLabel (id "yield") (id "h")], throw "e0" []]] == golden "
(func $on_label (param $c (ref $k0)) (result i32 (ref $k1))
  block $h (result i32 (ref $k1))
    local.get $c
    resume $k0 (on $yield $h)
    throw $e0
  end
)"

#guard compile "on_switch" [("c", ref "k0")] [.i32]
    [on (meth (get "c") "resume" []) [.onSwitch (id "sw")]] == golden "
(func $on_switch (param $c (ref $k0)) (result i32)
  local.get $c
  resume $k0 (on $sw switch)
)"

#guard compile "rt_on" [("c", ref "k0")] [.i32, ref "k1"]
    [do_ (some "h") [.i32, ref "k1"] [on (meth (get "c") "resume_throw" [e (.call (get "myexn") [int "3"])]) [.onLabel (id "yield") (id "h")], throw "e0" []]] == golden "
(func $rt_on (param $c (ref $k0)) (result i32 (ref $k1))
  block $h (result i32 (ref $k1))
    i32.const 3
    local.get $c
    resume_throw $k0 $myexn (on $yield $h)
    throw $e0
  end
)"

#guard compile "rtr_on" [("c", ref "k0"), ("e", nexn)] [.i32]
    [on (meth (get "c") "resume_throw_ref" [get "e"]) [.onSwitch (id "sw")]] == golden "
(func $rtr_on (param $c (ref $k0)) (param $e exnref) (result i32)
  local.get $e
  local.get $c
  resume_throw_ref $k0 (on $sw switch)
)"

/-! ## Divergence: trailing, and dead code after a `throw`

`throw` and `throw_ref` are statements in Wax (upstream's grammar rejects them inside an
expression), so divergence nested in an expression arises only through a block operand
(`1 + 'h: do i32 { throw_ref e; }`), tested in the next section. Here: values left before a
`throw` are dropped, code after it is not stacked, and a handler diverges. The goldens are
from `wax` v0.3.0 (`tests/wax-full/handlers/divergence.wax`). -/

#guard compile "trailing" [("x", .i32)] [.i32] [do_ (some "h") [.i32] [get "x", throw "e0" []]] ==
  golden "
(func $trailing (param $x i32) (result i32)
  block $h (result i32)
    local.get $x
    throw $e0
  end
)"
#guard compile "dead" [("x", .i32)] [.i32] [do_ (some "h") [.i32] [throw "e0" [], get "x"]] ==
  golden "
(func $dead (param $x i32) (result i32)
  block $h (result i32)
    throw $e0
    local.get $x
  end
)"
#guard compile "handler_diverges" [("k", .i32)] [.i32]
    [e (.try_ none (ft [.i32]) (blk [get "k"]) [(id "myexn", blk [throw "e0" []])] none)] == golden "
(func $handler_diverges (param $k i32) (result i32)
  try (result i32)
    local.get $k
  catch $myexn
    throw $e0
  end
)"

/-! ## Through the shared dispatcher: nesting and expression position

These need the dispatcher's recursion through the core and the other lanes. Goldens from
`wax` v0.3.0 (`tests/wax-full/handlers/e2e.wax`). -/

-- Divergence nested in an expression, through a block operand.
#guard compile "nested_div" [("e", nexn)] [.i32]
    [e (.binOp ⟨.add, l⟩ (int "1") (do_ (some "h") [.i32] [e (.throwRef (get "e"))]))] == golden "
(func $nested_div (param $e exnref) (result i32)
  i32.const 1
  block $h (result i32)
    local.get $e
    throw_ref
  end
  i32.add
)"
-- A resume under an operator.
#guard compile "resume_plus" [("c", ref "k0")] [.i32]
    [e (.binOp ⟨.add, l⟩ (meth (get "c") "resume" []) (int "1"))] == golden "
(func $resume_plus (param $c (ref $k0)) (result i32)
  local.get $c
  resume $k0
  i32.const 1
  i32.add
)"
-- A legacy `try` in expression position, its result inferred.
#guard compile "let_legacy" [("k", .i32)] [.i32]
    [e (.let_ [(some (id "y"), none)] (some (e (.try_ none (ft []) (blk [get "k"]) [] (some (blk [int "0"])))))),
     e (.binOp ⟨.add, l⟩ (get "y") (int "1"))] == golden "
(func $let_legacy (param $k i32) (result i32)
  (local $y i32)
  try (result i32)
    local.get $k
  catch_all
    i32.const 0
  end
  local.set $y
  local.get $y
  i32.const 1
  i32.add
)"
-- Registration order: the handlers lane comes before the calls slot (the last lane), which
-- takes unclaimed method calls as struct-field calls.
#guard let ns := Elab.config.lanes.map (·.name)
  ns.contains "handlers" && ns.idxOf "handlers" + 1 < ns.length
#guard let ns := Lower.lanes.map (·.name)
  ns.contains "handlers" && ns.idxOf "handlers" + 1 < ns.length

/-! ## Check position: an omitted `try` result takes the expected type

`check_instruction`: an annotated `let` checks its initializer against the annotation, and
the lane's check mode (`Handlers.checked`) gives an unannotated `try` that type, as
upstream's `annotate_omitted_block` does. This is what gives a `try` whose every branch
diverges its result type. Goldens from `wax` v0.3.0 (`tests/wax-full/handlers/checked.wax`).
A trailing statement of a function body is not yet elaborated in check position by
`elabFuncWith` (the same gap as the `if` case found by #7846), so there these forms still
get an empty block type. -/

#guard compile "ctt" [("k", .i32)] [.i32]
    [e (.let_ [(some (id "y"), some .i32)] (some (tryT none [] [e (.return_ (some (int "1")))] []))),
     get "y"] == golden "
(func $ctt (param $k i32) (result i32)
  (local $y i32)
  try_table (result i32)
    i32.const 1
    return
  end
  local.set $y
  local.get $y
)"
#guard compile "ctl" [("k", .i32)] [.i32]
    [e (.let_ [(some (id "y"), some .i32)] (some (e (.try_ none (ft [])
      (blk [e (.return_ (some (int "1")))]) [] (some (blk [e (.return_ (some (int "2")))])))))),
     get "y"] == golden "
(func $ctl (param $k i32) (result i32)
  (local $y i32)
  try (result i32)
    i32.const 1
    return
  catch_all
    i32.const 2
    return
  end
  local.set $y
  local.get $y
)"
#guard compile "ctc" [("k", .i32)] [.i32]
    [e (.let_ [(some (id "y"), some .i32)] (some (e (.tryCatch none (ft [])
      (blk [e (.return_ (some (int "1")))]) [arm none false [e (.return_ (some (int "2")))]])))),
     get "y"] == golden "
(func $ctc (param $k i32) (result i32)
  (local $y i32)
  block $join (result i32)
    block $catch
      try_table (result i32)
        (catch_all $catch)
        i32.const 1
        return
      end
      br $join
    end
    i32.const 2
    return
  end
  local.set $y
  local.get $y
)"
-- A structured `try` whose arms leave values: in check position its result is the
-- expected type (outside it, it is inferred: see B2 below).
#guard compile "ctv" [("k", .i32)] [.i32]
    [e (.let_ [(some (id "y"), some .i32)] (some (e (.tryCatch none (ft [])
      (blk [get "k"]) [arm (some "e0") false [int "0"]])))),
     get "y"] == golden "
(func $ctv (param $k i32) (result i32)
  (local $y i32)
  block $join (result i32)
    block $catch
      try_table (result i32)
        (catch $e0 $catch)
        local.get $k
      end
      br $join
    end
    i32.const 0
  end
  local.set $y
  local.get $y
)"

/-! ## Operands: `annotate_omitted_blocks`

An unannotated block-construct operand of `suspend`, the resume family, `switch` or
`k::bind` takes the type its consumer expects (through `Hooks.elabChecked` and the lane's
check mode), as upstream fills it. `throw` does not: upstream rejects an unannotated
diverging `try` payload, and so does the lane. Goldens from `wax` v0.3.0
(`tests/wax-full/handlers/operands.wax`). -/

#guard compile "op_resume" [("c", ref "k1")] [.i32]
    [meth (get "c") "resume" [e (.try_ none (ft []) (blk [e (.return_ (some (int "0")))]) [] (some (blk [e (.return_ (some (int "1")))])))]] == golden "
(func $op_resume (param $c (ref $k1)) (result i32)
  try (result i32)
    i32.const 0
    return
  catch_all
    i32.const 1
    return
  end
  local.get $c
  resume $k1
)"

#guard compile "op_suspend" [] [.i32]
    [e (.suspend (id "yield") [tryT none [] [e (.return_ (some (int "2")))] []])] == golden "
(func $op_suspend (result i32)
  try_table (result i32)
    i32.const 2
    return
  end
  suspend $yield
)"

/-- Only the source constructor fills the omitted result of this diverging operand.
The dedicated node carries both type immediates and types its operands as written. -/
def bindTry (dedicated : Bool) (results : List ValType) : String :=
  let args := [tryT none results [e (.return_ (some (get "d")))] [], get "c"]
  let bind := if dedicated then e (.contBind (id "k1") (id "k0") args)
    else path "k0" "bind" args
  compile "op_bind" [("c", ref "k1"), ("d", ref "k0")] [ref "k0"] [bind]

#guard bindTry false [] == golden "
(func $op_bind (param $c (ref $k1)) (param $d (ref $k0)) (result (ref $k0))
  try_table (result i32)
    local.get $d
    return
  end
  local.get $c
  cont.bind $k1 $k0
)"
#guard bindTry true [.i32] == bindTry false []
#guard bindTry true [] == "elab error: This instruction expects 2 operand(s) but 1 was/were provided."

#guard compile "op_rthrow" [("c", ref "k0")] [.i32]
    [meth (get "c") "resume_throw" [e (.call (get "myexn") [tryT none [] [e (.return_ (some (int "3")))] []])]] == golden "
(func $op_rthrow (param $c (ref $k0)) (result i32)
  try_table (result i32)
    i32.const 3
    return
  end
  local.get $c
  resume_throw $k0 $myexn
)"

-- `throw` takes its payload as written (upstream: "This instruction expects 1 operand(s)
-- but 0 was/were provided.").
#guard compile "op_throw" [("k", .i32)] [] [throw "myexn" [tryT none [] [e (.return_ none)] []]] ==
  "elab error: This instruction expects 1 operand(s) but 0 was/were provided."

/-! ## Compiler boundaries versus upstream language restrictions

The 26 rejected bodies (25 above, `op_throw` with the operands) are **upstream language restrictions**: `wax` v0.3.0 rejects
each one too, with the same message except case 23. The bodies below are **compiler
boundaries**: upstream accepts each one (`tests/wax-full/handlers/boundaries.txt`, checked
by `check.sh`), and this lane, run in isolation, reports it as not implemented. None of
them is accepted with a different meaning. B1 (block parameters on a `try`) and B2 (the
structured `try`'s result) were boundaries and are implemented now; their guards are
goldens. B3 arises only without the gc lane's relation: in production (`Elab.configWith`,
`refs := GC.refOps`) the same body is accepted with upstream's bytes. -/

/-- Continuation `k1o` over an open function type `ft1o` with a subtype `ft1s`. -/
def menvSub : ModuleEnv :=
  { menv with types := menv.types ++ [("ft1o", { fnT [.i32] [.i32] with final := false }),
      ("ft1s", { fnT [.i32] [.i32] with supertype := some (id "ft1o") }), ("k1o", contT "ft1o")] }

/-- What the gc lane's `TypeTable.refSub` answers for `type ft1s : ft1o = …`. -/
def subOracle (a b : RefType) : Bool :=
  (!a.nullable || b.nullable) && match a.typ, b.typ with
    | .type_ x, .type_ y => x.desc == y.desc || (x.desc == "ft1s" && y.desc == "ft1o")
    | _, _ => false

-- B1 (implemented). Block parameters on a `try_table`: the argument comes off the stack and
-- the body's hole takes it (`wax` v0.3.0's WAT for `x; try (i32) -> i32 { _ + 1; } catch []`).
#guard compile "a" [("x", .i32)] [.i32] [get "x",
    e (.tryTable none ⟨[⟨(none, .i32), l⟩], [.i32]⟩ [] (blk [e (.binOp ⟨.add, l⟩ (e .hole) (int "1"))]))] == golden "
(func $a (param $x i32) (result i32)
  local.get $x
  try_table (param i32) (result i32)
    i32.const 1
    i32.add
  end
)"
-- B2 (implemented). A structured `try` with omitted results as a function's trailing value takes the
-- function's result (`block_contents` routes it through `check_instruction`); this is
-- `wax` v0.3.0's WAT for `fn a(k: i32) -> i32 { try { k; } catch { e0 => { 0; } } }`.
-- Elsewhere its result is inferred (`trycatch_inference`), as in the next guard
-- (`wax` v0.3.0's WAT for `let x = try { k; } catch { e0 => { 0; } }; x;`).
#guard compile "a" [("k", .i32)] [.i32]
    [e (.tryCatch none (ft []) (blk [get "k"]) [arm (some "e0") false [int "0"]])] == golden "
(func $a (param $k i32) (result i32)
  block $join (result i32)
    block $catch
      try_table (result i32)
        (catch $e0 $catch)
        local.get $k
      end
      br $join
    end
    i32.const 0
  end
)"
#guard compile "a" [("k", .i32)] [.i32]
    [e (.let_ [(some (id "x"), none)] (some (e (.tryCatch none (ft []) (blk [get "k"]) [arm (some "e0") false [int "0"]])))),
     get "x"] == golden "
(func $a (param $k i32) (result i32)
  (local $x i32)
  block $join (result i32)
    block $catch
      try_table (result i32)
        (catch $e0 $catch)
        local.get $k
      end
      br $join
    end
    i32.const 0
  end
  local.set $x
  local.get $x
)"
-- B3. Subtyping between declared types, without the gc lane's relation (`noGC`: no
-- `RefOps` and no `sharedRefSub`). Once the registry wires `refs := GC.refOps`, the lane
-- asks it first and this body is accepted with upstream's WAT (checked locally against
-- #7749 @ `b0d290b`)…
#guard compile "a" [("f", ref "ft1s")] [ref "k1o"] [path "k1o" "new" [get "f"]] (mod := menvSub) (noGC := true) ==
  "elab error: subtyping `&ft1s ≤ &?ft1o` between declared types is not elaborated yet (gc lane)"
-- …and with it, as the wiring passes it (`sharedRefSub := some G.types.refSub`).
#guard compile "a" [("f", ref "ft1s")] [ref "k1o"] [path "k1o" "new" [get "f"]]
    (mod := menvSub) (refSub := some subOracle) == golden "
(func $a (param $f (ref $ft1s)) (result (ref $k1o))
  local.get $f
  cont.new $k1o
)"
-- The shared relation is authoritative over the local one: it can also reject what the
-- local one accepts. (`Hooks.refs`, when wired, is asked before it.)
#guard compile "a" [("c", ref "k0")] [.i32] [meth (get "c") "resume" []]
    (refSub := some fun _ _ => false) (noGC := true) ==
  "elab error: This expression has type '&k0' but is expected to have type '&?k0'."


/-! ## Inference and remaining gaps -/

-- An unannotated `try_table` infers its result (`i32` here). Left unused in a function
-- without results it is rejected, as upstream rejects it (`fn a(x: i32) { try { x; } catch []; }`).
#guard compile "a" [("x", .i32)] [] [tryT none [] [get "x"] []] ==
  "elab error: the body leaves 1 values, the function returns 0"
-- Used, it is the function's result, and lowers with the inferred block type.
#guard compile "a" [("x", .i32)] [.i32] [tryT none [] [get "x"] []] == golden "
(func $a (param $x i32) (result i32)
  try_table (result i32)
    local.get $x
  end
)"
-- Subtyping between two declared non-continuation types (gc lane). Case 23 above is
-- rejected this way, not with upstream's type error.
#guard compile "a" [("f", ref "ft0")] [ref "k1"] [path "k1" "new" [get "f"]] (noGC := true) ==
  "elab error: subtyping `&ft0 ≤ &?ft1` between declared types is not elaborated yet (gc lane)"
-- A continuation type is only below `cont`: decided here, without the gc lane.
#guard compile "a" [("c", ref "k0")] [.i32] [meth (get "c") "resume_throw_ref" [get "c"]] ==
  "elab error: This expression has type '&k0' but is expected to have type '&?exn'."
-- Block parameters. With parameters, omitted results mean none, so the unused parameter
-- remains on the stack (upstream: "This value remains on the stack."). The statement takes
-- its arguments off the stack first (`Elab.seqWith`), so with an empty stack that is the
-- error.
#guard compile "a" [] [] [int "1", e (.tryTable none ⟨[⟨(none, .i32), l⟩], []⟩ [] (blk []))] ==
  "elab error: This value remains on the stack."
#guard compile "a" [] [] [e (.tryTable none ⟨[⟨(none, .i32), l⟩], []⟩ [] (blk []))] ==
  "elab error: Expecting 1 argument(s) from the stack, but there are 0."

/-! ## A catch into a block whose result is being inferred

The catch's values join the block's collected exits, as a `br` does (control lane). -/

#guard (match Elab.run {} (do
      modify fun st => { st with labels := [⟨some "h", none, [], false⟩] }
      Handlers.checkCatches henv [.catchRef (id "myexn") (id "h")]
      let info := (← MonadState.get).labels.head!
      let tys ← (info.collected.head!).mapM getT
      return (info.taken, tys.toList)) with
    | .ok ((true, [.valtype ⟨.i32, none⟩, .valtype ⟨.ref ⟨false, .exn⟩, none⟩]), _) => true
    | _ => false)

/-! ## Labels: the function's result label, and capture avoidance -/

-- A catch that targets the function's result label is emitted as its depth: 0 from the
-- body, since catches are resolved outside their `try_table` (`e2e.wax`, `let_try`)…
#guard compile "let_try" [("k", .i32)] [.i32] (label := some "f")
    [e (.let_ [(some (id "y"), none)] (some (tryT none [] [get "k"] [.catch (id "myexn") (id "f")]))),
     get "y"] == golden "
(func $let_try (param $k i32) (result i32)
  (local $y i32)
  try_table (result i32)
    (catch $myexn 0)
    local.get $k
  end
  local.set $y
  local.get $y
)"
-- …and 1 from inside a `do`.
#guard (compile "a" [("k", .i32)] [.i32] (label := some "f")
    [do_ none [] [tryT none [] [throw "e0" []] [.catch (id "myexn") (id "f")]], get "k"]).splitOn "\n"
    |>.contains "(catch $myexn 1)"
-- A structured `try` inside blocks named `catch` and `join` picks fresh names.
#guard Handlers.freshTryLabels ["catch", "join", "catch_1"] 2 == some (["catch1", "catch_11"], "join1")

end

end Silmaril.Wasm.Wax.Full.Lower.HandlersTests
