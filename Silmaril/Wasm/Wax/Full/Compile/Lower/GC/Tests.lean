module

import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

/-! # Tests of the gc lane, end to end

Each function is elaborated by the gc lane composed with the numeric and locals
lanes, then lowered, and the result is compared with the reference compiler
(`wax` v0.3.0, `-f wat`). The source is `tests/wax-full/gc/gc.wax`, the reference
output `gc.wat`; `unfold.py gc.wat` prints the unfolded lines compared here, and
`golden.sh` regenerates them from the release binary.

Until the shared dispatcher calls the gc lane (`Elab.Body`, `Lower.Body`), the
composition is local to this file (`dispatch`, `lowerD`). The gc lane is consulted
first, then its hooks: the signed-cast hook for `as i32_s`-style casts and the
reference-equality hook for `==`/`!=`. Everything else goes to the shared dispatcher.
Values reach the gc lane through parameters and literals, and leave it as function
results: a gc value nested under a construct of another lane (`let s = {…}`) needs
that lane to call back, which is the wiring's job.

The rejections are the reference compiler's rejections of the same functions (its
diagnostic is quoted), plus the constructs this lane reports as unimplemented.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.GC.Tests

meta section

open Target Elab Elab.GC

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def tref (n : String) (nullable := false) : ValType := .ref ⟨nullable, .type_ (id n)⟩
def aref (h : HeapType) (nullable := false) : ValType := .ref ⟨nullable, h⟩

/-! ## The declared types of `gc.wax` -/

def fld (n : String) (mutable : Bool) (t : StorageType) : Located (Ident × FieldType) :=
  ⟨(id n, ⟨mutable, t⟩), l⟩
def def1 (n : String) (t : CompType) (super : Option String := none) (final := true) : RecType :=
  [⟨(id n, ⟨t, super.map id, final, none, none⟩), l⟩]

def recs : List RecType := [
  def1 "point" (.struct [fld "x" false (.value .i32), fld "y" true (.value .i32)]) none false,
  def1 "point3" (.struct [fld "x" false (.value .i32), fld "y" true (.value .i32),
    fld "z" false (.value .i64)]) (some "point"),
  def1 "bytes" (.array ⟨true, .packed .i8⟩),
  def1 "ints" (.array ⟨true, .value .i32⟩),
  def1 "cell" (.struct [fld "v" true (.packed .i16), fld "r" false (.value (tref "point" true))])]

def types : TypeTable := TypeTable.ofRecTypes recs

/-- The module's segments: `data d = "abcd"; elem e: &?func = [g];`. -/
def G : GCEnv := { types, elems := [("e", ⟨true, .func⟩)], datas := ["d"] }
def L : LEnv := { elems := ["e"] }

def infoOf (T : TypeTable) : TypeInfo :=
  { structFields := fun n => (T.structFields? n).map (·.map (·.1.desc)) }

/-! ## The composition

The gc lane registered with the shared dispatcher as the integrator will (#7730): its
lane between handlers and calls, its reference operations (`Config.refs`) and its check
mode (`Config.checked`). The shared `elabWith`/`lowerWith` offer casts and reference
comparisons to the lanes. Function bodies are elaborated with the last statement in
checking position against a single result, so an allocation there may omit its name. -/

def gcLane (G : GCEnv) : ElabLane := Elab.GC.laneWith fun _ => G
def cfgFor (G : GCEnv) : Config :=
  { lanes := [Elab.Control.lane, Elab.Methods.lane, Elab.Memory.lane, Elab.Simd.lane, gcLane G,
      Elab.Handlers.lane, Elab.Calls.lane]
    refs := refOpsWith fun _ => G
    checked := [checkedWith fun _ => G] }

def dispatch (G : GCEnv) : Instr Loc → ElabM TypedInstr := elabWith (cfgFor G)
def hooksFor (G : GCEnv) : Hooks := mkHooks (cfgFor G)

def elabFn (G : GCEnv) (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : ElabM (List TypedInstr) := withScope do
  for (n, t) in params do bindLocal n (← fresh (.valtype (← resolveValType l t))) l
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType l r))
  modify fun s => { s with returns := rets.toArray }
  let mut out := []
  for (i, k) in body.zipIdx do
    let i' ← match results, k + 1 == body.length with
      | [r], true => elabCheckedWith (cfgFor G) ⟨r, none⟩ i
      | _, _ => dispatch G i
    out := out ++ [i']
  let stack := out.foldl (fun acc j => acc ++ j.info.cells) #[]
  unless stack.size == results.length do fail l "result count"
  for (c, r) in stack.toList.zip results do checkWith (hooksFor G) l c ⟨r, none⟩
  return out

def lowerLanes (L : LEnv) : List LowerLane :=
  [Lower.Control.lane, Lower.Methods.lane, Lower.Memory.lane, Lower.Simd.lane, Lower.GC.lane L,
   Lower.Handlers.lane, Lower.Calls.lane]

def lowerD (L : LEnv) : TypedInstr → LowerM (List TInstr) := lowerWith (lowerLanes L)

/-! ## Rendering, as `unfold.py` prints -/

def showIdx : TIdx → String | .id s => "$" ++ s | .num n => toString n
def showHeap (h : Target.HeapType TIdx) : String :=
  match h with
  | .type x => showIdx x
  | .exact x => "(exact " ++ showIdx x ++ ")"
  | h => h.keyword.getD "?"
/-- As the reference printer: `(ref null h)` for an abstract `h` is `hred`. -/
def showRef (r : Target.RefType TIdx) : String :=
  match r.nullable, r.typ.keyword with
  | true, some k => k ++ "ref"
  | _, _ => "(ref " ++ (if r.nullable then "null " else "") ++ showHeap r.typ ++ ")"
def sg : Target.Signage → String | .signed => "_s" | .unsigned => "_u"
def showI : TInstr → String
  | .localGet x => "local.get " ++ showIdx x
  | .const (.i32 s) => "i32.const " ++ s | .const (.i64 s) => "i64.const " ++ s
  | .refNull h => "ref.null " ++ showHeap h
  | .refAsNonNull => "ref.as_non_null" | .refEq => "ref.eq" | .refIsNull => "ref.is_null"
  | .refTest r => "ref.test " ++ showRef r | .refCast r => "ref.cast " ++ showRef r
  | .structNew t => "struct.new " ++ showIdx t
  | .structNewDefault t => "struct.new_default " ++ showIdx t
  | .structGet s t f => "struct.get" ++ (s.map sg).getD "" ++ " " ++ showIdx t ++ " " ++ showIdx f
  | .structSet t f => "struct.set " ++ showIdx t ++ " " ++ showIdx f
  | .arrayNew t => "array.new " ++ showIdx t
  | .arrayNewDefault t => "array.new_default " ++ showIdx t
  | .arrayNewFixed t n => s!"array.new_fixed {showIdx t} {n}"
  | .arrayGet s t => "array.get" ++ (s.map sg).getD "" ++ " " ++ showIdx t
  | .arraySet t => "array.set " ++ showIdx t
  | .refI31 => "ref.i31" | .i31Get s => "i31.get" ++ sg s
  | .i32WrapI64 => "i32.wrap_i64" | .i64ExtendI32 s => "i64.extend_i32" ++ sg s
  | .externConvertAny => "extern.convert_any" | .anyConvertExtern => "any.convert_extern"
  | .unOp (.i32 .eqz) => "i32.eqz"
  | .block lbl _ body => "block" ++ ((lbl.map (" $" ++ ·)).getD "") ++ " [" ++ "; ".intercalate (body.map showI) ++ "]"
  | .brOnNull x => "br_on_null " ++ showIdx x
  | .brOnNonNull x => "br_on_non_null " ++ showIdx x
  | .brOnCast x a b => "br_on_cast " ++ showIdx x ++ " " ++ showRef a ++ " " ++ showRef b
  | .brOnCastFail x a b => "br_on_cast_fail " ++ showIdx x ++ " " ++ showRef a ++ " " ++ showRef b
  | .brOnCastDescEq x a b => "br_on_cast_desc_eq " ++ showIdx x ++ " " ++ showRef a ++ " " ++ showRef b
  | .brOnCastDescEqFail x a b => "br_on_cast_desc_eq_fail " ++ showIdx x ++ " " ++ showRef a ++ " " ++ showRef b
  | .localSet x => "local.set " ++ showIdx x
  | .drop => "drop" | .unreachable => "unreachable" | .return => "return"
  | .structNewDesc t => "struct.new_desc " ++ showIdx t
  | .structNewDefaultDesc t => "struct.new_default_desc " ++ showIdx t
  | .refGetDesc t => "ref.get_desc " ++ showIdx t
  | .refCastDescEq r => "ref.cast_desc_eq " ++ showRef r
  | .arrayNewData t d => "array.new_data " ++ showIdx t ++ " " ++ showIdx d
  | .arrayNewElem t e => "array.new_elem " ++ showIdx t ++ " " ++ showIdx e
  | .arrayLen => "array.len"
  | .arrayFill t => "array.fill " ++ showIdx t
  | .arrayCopy t u => "array.copy " ++ showIdx t ++ " " ++ showIdx u
  | .arrayInitData t d => "array.init_data " ++ showIdx t ++ " " ++ showIdx d
  | .arrayInitElem t e => "array.init_elem " ++ showIdx t ++ " " ++ showIdx e
  | _ => "?"

/-- Elaborate and lower one function; render its body as `unfold.py` does. -/
def compile (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (env : ModuleEnv := {}) (G : GCEnv := G) (L : LEnv := L) : String :=
  match Elab.run env (elabFn G params results body) with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    let st0 : LState := params.foldl (fun s (n, _) =>
      let (w, ns) := s.ns.add n; { s with ns, locals := (n, w) :: s.locals }) {}
    match ((typed.mapM (lowerD L)).run ⟨store, infoOf G.types⟩).run st0 with
    | .ok (code, _) => "; ".intercalate (code.flatten.map showI)
    | .error m => "lower error: " ++ m

def rejects (params : List (String × ValType)) (results : List ValType) (body : List (Instr Loc))
    (msg : String) (G : GCEnv := G) : Bool :=
  compile params results body (G := G) == "elab error: " ++ msg

/-! ## Allocation and access -/

#guard compile [("a", .i32), ("b", .i32)] [tref "point"]
    [e (.struct (some (id "point")) [(id "x", some (get "a")), (id "y", some (get "b"))])] ==
  "local.get $a; local.get $b; struct.new $point"
-- The name is inferred from the field set (only `point3` has `x`, `y`, `z`); `{x}` is a pun.
#guard compile [("x", .i32), ("z", .i64)] [tref "point3"]
    [e (.struct none [(id "x", none), (id "y", some (int "2")), (id "z", none)])] ==
  "local.get $x; i32.const 2; local.get $z; struct.new $point3"
#guard compile [] [tref "cell"] [e (.structDefault (some (id "cell")))] ==
  "struct.new_default $cell"
#guard compile [("p", tref "point")] [.i32] [e (.structGet (get "p") (id "x"))] ==
  "local.get $p; struct.get $point $x"
#guard compile [("p", tref "point"), ("v", .i32)] [] [e (.structSet (get "p") (id "y") (get "v"))] ==
  "local.get $p; local.get $v; struct.set $point $y"
-- Packed fields: read only under a signed cast.
#guard compile [("c", tref "cell")] [.i32]
    [e (.cast (e (.structGet (get "c") (id "v"))) (.signedtype .i32 .signed false))] ==
  "local.get $c; struct.get_s $cell $v"
#guard compile [("c", tref "cell")] [.i64]
    [e (.cast (e (.structGet (get "c") (id "v"))) (.signedtype .i64 .unsigned false))] ==
  "local.get $c; struct.get_u $cell $v; i64.extend_i32_u"
#guard compile [("n", .i32)] [tref "ints"] [e (.array (some (id "ints")) (int "7") (get "n"))] ==
  "i32.const 7; local.get $n; array.new $ints"
#guard compile [("n", .i32)] [tref "bytes"] [e (.arrayDefault (some (id "bytes")) (get "n"))] ==
  "local.get $n; array.new_default $bytes"
#guard compile [("a", .i32)] [tref "ints"] [e (.arrayFixed (some (id "ints")) [get "a", int "2", int "3"])] ==
  "local.get $a; i32.const 2; i32.const 3; array.new_fixed $ints 3"
#guard compile [("a", tref "ints"), ("i", .i32)] [.i32] [e (.arrayGet (get "a") (get "i"))] ==
  "local.get $a; local.get $i; array.get $ints"
#guard compile [("a", tref "bytes"), ("i", .i32)] [.i32]
    [e (.cast (e (.arrayGet (get "a") (get "i"))) (.signedtype .i32 .unsigned false))] ==
  "local.get $a; local.get $i; array.get_u $bytes"
#guard compile [("a", tref "ints"), ("i", .i32), ("v", .i32)] []
    [e (.arraySet (get "a") (get "i") (get "v"))] ==
  "local.get $a; local.get $i; local.get $v; array.set $ints"
-- A nested construction takes its name from the field type, and so may omit it.
#guard compile [] [tref "cell"] [e (.struct (some (id "cell"))
    [(id "v", some (int "3")), (id "r", some (e (.struct (some (id "point"))
      [(id "x", some (int "1")), (id "y", some (int "2"))])))])] ==
  "i32.const 3; i32.const 1; i32.const 2; struct.new $point; struct.new $cell"
#guard compile [] [tref "cell"] [e (.struct (some (id "cell"))
    [(id "v", some (int "3")), (id "r", some (e (.struct none
      [(id "x", some (int "1")), (id "y", some (int "2"))])))])] ==
  "i32.const 3; i32.const 1; i32.const 2; struct.new $point; struct.new $cell"

/-! ## Casts, tests, nullability -/

#guard compile [("p", tref "point")] [tref "point3"] [e (.cast (get "p") (.valtype (tref "point3")))] ==
  "local.get $p; ref.cast (ref $point3)"
#guard compile [("p", tref "point" true)] [tref "point3" true]
    [e (.cast (get "p") (.valtype (tref "point3" true)))] ==
  "local.get $p; ref.cast (ref null $point3)"
-- Subsumption is free; an explicit upcast is still a `ref.cast`.
#guard compile [("p", tref "point3")] [tref "point"] [get "p"] == "local.get $p"
#guard compile [("p", tref "point3")] [aref .any] [e (.cast (get "p") (.valtype (aref .any)))] ==
  "local.get $p; ref.cast (ref any)"
#guard compile [("p", tref "point" true)] [.i32] [e (.test (get "p") ⟨false, .type_ (id "point3")⟩)] ==
  "local.get $p; ref.test (ref $point3)"
#guard compile [("p", tref "point" true)] [tref "point"] [e (.nonNull (get "p"))] ==
  "local.get $p; ref.as_non_null"
#guard compile [] [tref "point" true] [e .null] == "ref.null $point"
#guard compile [] [tref "point" true] [e (.cast (e .null) (.valtype (tref "point" true)))] ==
  "ref.null $point"
#guard compile [] [tref "point"] [e (.cast (e .null) (.valtype (tref "point")))] ==
  "ref.null $point; ref.cast (ref $point)"
#guard compile [("a", tref "point" true)] [.i32] [e (.unOp ⟨.not, l⟩ (get "a"))] ==
  "local.get $a; ref.is_null"

/-! ## Reference equality -/

def cmp (op : BinOp) (a b : Instr Loc) : Instr Loc := e (.binOp ⟨op, l⟩ a b)

#guard compile [("a", tref "point" true), ("b", tref "point" true)] [.i32] [cmp .eq (get "a") (get "b")] ==
  "local.get $a; local.get $b; ref.eq"
#guard compile [("a", tref "point" true), ("b", tref "point" true)] [.i32] [cmp .ne (get "a") (get "b")] ==
  "local.get $a; local.get $b; ref.eq; i32.eqz"
#guard compile [("a", tref "point" true)] [.i32] [cmp .eq (get "a") (e .null)] ==
  "local.get $a; ref.null none; ref.eq"

/-! ## `i31` and the `any`/`extern` conversions -/

def cast (v : Instr Loc) (t : ValType) : Instr Loc := e (.cast v (.valtype t))
def scast (v : Instr Loc) (t : NumType) (s : Signage) : Instr Loc := e (.cast v (.signedtype t s false))

#guard compile [("i", .i32)] [aref .i31] [cast (get "i") (aref .i31)] == "local.get $i; ref.i31"
#guard compile [("i", .i64)] [aref .i31] [cast (get "i") (aref .i31)] ==
  "local.get $i; i32.wrap_i64; ref.i31"
#guard compile [("r", aref .i31)] [.i32] [scast (get "r") .i32 .signed] == "local.get $r; i31.get_s"
#guard compile [("r", aref .any)] [.i32] [scast (get "r") .i32 .unsigned] ==
  "local.get $r; ref.cast (ref i31); i31.get_u"
#guard compile [("r", aref .any)] [.i64] [scast (get "r") .i64 .signed] ==
  "local.get $r; ref.cast (ref i31); i31.get_s; i64.extend_i32_s"
#guard compile [("r", aref .any)] [aref .extern] [cast (get "r") (aref .extern)] ==
  "local.get $r; extern.convert_any"
#guard compile [("i", .i32)] [aref .extern] [cast (get "i") (aref .extern)] ==
  "local.get $i; ref.i31; extern.convert_any"
#guard compile [("e", aref .extern true)] [aref .any true] [cast (get "e") (aref .any true)] ==
  "local.get $e; any.convert_extern"
#guard compile [("e", aref .extern true)] [aref .any] [cast (get "e") (aref .any)] ==
  "local.get $e; any.convert_extern; ref.cast (ref any)"
#guard compile [("e", aref .extern)] [tref "point"] [cast (get "e") (tref "point")] ==
  "local.get $e; any.convert_extern; ref.cast (ref $point)"
#guard compile [] [aref .i31] [cast (int "5") (aref .i31)] == "i32.const 5; ref.i31"

/-! ## Casts to an alias

A cast to an alias of a reference type is the gc lane's, lowered at the resolved type;
a cast to an alias of a numeric type is left to the numeric lane, with the state
untouched. -/

def aliasEnv : ModuleEnv := { aliases := [("pr", tref "point"), ("num", .i32)] }
#guard compile [("p", tref "point3")] [tref "point"] [cast (get "p") (.alias (id "pr"))] aliasEnv ==
  "local.get $p; ref.cast (ref $point)"
#guard (Elab.run aliasEnv (do
    bindLocal "x" (← fresh (.valtype ⟨.i64, none⟩)) l
    let before := (← (MonadState.get : ElabM State)).store.nodes.size
    let r ← Elab.GC.elab? G (dispatch G) (cast (get "x") (.alias (id "num")))
    return (r.isNone, (← (MonadState.get : ElabM State)).store.nodes.size == before))).toOption.map (·.1) == some (true, true)

/-! ## Rejections

The reference compiler rejects each of these (its message after `--`). -/

-- There is no field named 'z'.
#guard rejects [("p", tref "point")] [.i32] [e (.structGet (get "p") (id "z"))] "there is no field named `z`"
-- This field is immutable and cannot be assigned.
#guard rejects [("p", tref "point")] [] [e (.structSet (get "p") (id "x") (int "1"))] "the field `x` is immutable"
-- There is no field named 'y'.
#guard rejects [] [tref "point"] [e (.struct (some (id "point")) [(id "x", some (int "1"))])] "missing field `y`"
-- This structure provides 3 field(s) but 2 was/were expected.
#guard rejects [] [tref "point"] [e (.struct (some (id "point"))
    [(id "x", some (int "1")), (id "y", some (int "2")), (id "z", some (int "3"))])]
  "the struct provides 3 fields, its type has 2"
-- This type has no default value for all its fields (`r` is a non-null reference in upstream's
-- test; here `cell.r` is nullable, so a struct with a non-null field is declared on the fly).
#guard (Elab.run {} (do
    let T := TypeTable.ofRecTypes [def1 "nn" (.struct [fld "r" false (.value (tref "nn"))])]
    let _ ← (construct? { types := T } (dispatch G) none (e (.structDefault (some (id "nn"))))).getD (fail l "not claimed")
    pure ())).toOption.isNone
-- (type mismatch, no message) a supertype is not a subtype, and nullable is not non-null.
#guard rejects [("p", tref "point")] [tref "point3"] [get "p"] "type mismatch"
#guard rejects [("p", tref "point" true)] [tref "point"] [get "p"] "type mismatch"
-- This expression has type 'null' but is expected to have type '&point'.
#guard rejects [] [tref "point"] [e .null] "type mismatch"
-- This expression has type 'i16' but is expected to have type 'i32'.
#guard rejects [("c", tref "cell")] [.i32] [e (.structGet (get "c") (id "v"))] "type mismatch"
-- This value of type '&point' cannot be cast to the target type.
#guard rejects [("p", tref "point")] [aref .func] [cast (get "p") (aref .func)]
  "this value cannot be cast to the target type"
-- This value of type 'f32' cannot be cast to the target type.
#guard rejects [("x", .f32)] [aref .i31] [cast (get "x") (aref .i31)] "this value cannot be cast to the target type"
-- (type mismatch) a test is within the operand's hierarchy.
#guard rejects [("p", tref "point")] [.i32] [e (.test (get "p") ⟨false, .func⟩)] "type mismatch"
-- Expected reference.
#guard rejects [("x", .i32)] [tref "point"] [e (.nonNull (get "x"))] "expected a reference"
-- (mismatch) `ref.eq` needs `eqref`s: `extern` is not one, and a number is not a reference.
#guard rejects [("a", aref .extern), ("b", aref .extern)] [.i32] [cmp .eq (get "a") (get "b")]
  "operand types do not match the operator"
#guard rejects [("a", tref "point"), ("b", .i32)] [.i32] [cmp .eq (get "a") (get "b")]
  "operand types do not match the operator"
-- This expression has type 'i64' but is expected to have type 'i32'.
#guard rejects [("a", tref "ints"), ("i", .i64)] [.i32] [e (.arrayGet (get "a") (get "i"))] "type mismatch"
-- Expected array type. / Expected struct.
#guard rejects [("p", tref "point")] [.i32] [e (.arrayGet (get "p") (int "0"))] "expected an array"
#guard rejects [("a", tref "ints")] [.i32] [e (.structGet (get "a") (id "x"))] "expected a struct"
-- The type 'nosuch' is not bound.
#guard rejects [("p", tref "point")] [tref "point"] [cast (get "p") (tref "nosuch")] "the type `nosuch` is not bound"
#guard rejects [] [tref "point"] [e (.struct (some (id "nosuch")) [(id "x", some (int "1"))])]
  "the type `nosuch` is not bound"
-- This expression has type 'float' but is expected to have type 'i32'.
#guard rejects [] [tref "ints"] [e (.array (some (id "ints")) (e (.float "1.5")) (int "3"))] "type mismatch"
-- An immutable array.
#guard (Elab.run {} (do
    let T := TypeTable.ofRecTypes [def1 "ro" (.array ⟨false, .value .i32⟩)]
    bindLocal "a" (← fresh (.valtype ⟨tref "ro", none⟩)) l
    let _ ← Elab.GC.elab? { types := T } (dispatch G) (e (.arraySet (get "a") (int "0") (int "1")))
    pure ())).toOption.isNone

/-- With several struct types sharing a field set, the expected type picks one (upstream
accepts `fn f() -> &point { {x: 1, y: 2}; }` with an `other = {x, y}` declared). -/
def typesAmbiguous : TypeTable := TypeTable.ofRecTypes (recs ++
  [def1 "other" (.struct [fld "x" false (.value .i32), fld "y" true (.value .i32)])])
def xy : Instr Loc := e (.struct none [(id "x", some (int "1")), (id "y", some (int "2"))])
#guard (Elab.run {} (do
    let c ← (construct? { types := typesAmbiguous } (dispatch G) (some ⟨tref "point", none⟩) xy).getD (fail l "not claimed")
    getT ((← single c))) |>.toOption.map (·.1)) ==
  some (.valtype ⟨tref "point", none⟩)
-- Without an expected type the same literal is ambiguous; with one type only it is not.
#guard (Elab.run {} ((construct? { types := typesAmbiguous } (dispatch G) none xy).getD (fail l "not claimed"))).toOption.isNone
#guard (Elab.run {} ((construct? G (dispatch G) none xy).getD (fail l "not claimed"))).toOption.isSome

/-! ## Unimplemented constructs are reported, not accepted -/

#guard rejects [("e", aref .func)] [aref .func]
    [e (.cast (get "e") (.functype false ⟨[], []⟩))]
  "not elaborated yet: a cast to an inline function type needs a synthesized type (module lane)"

/-! ## String literals (`str.wax`; `str.wat` is its desugared form, through the binary)

A string is an `array.new_fixed` of its bytes (an `i8` array) or of its UTF-16 code
units (an `i16` array). An untyped string, or one naming a type equal to the default
`<string>` (`[mut i8]`, final, alone in its group), is built with the **last** such
declared type, as upstream's desugaring picks it (`$b2` below). -/

def strRecs : List RecType := [
  def1 "bytes" (.array ⟨true, .packed .i8⟩), def1 "b2" (.array ⟨true, .packed .i8⟩),
  def1 "ws" (.array ⟨true, .packed .i16⟩), def1 "chars" (.array ⟨false, .packed .i8⟩),
  def1 "ints" (.array ⟨true, .value .i32⟩)]
def GT : GCEnv := { types := TypeTable.ofRecTypes strRecs }
def str (t : Option String) (bytes : List UInt8) : Instr Loc := e (.string (t.map (⟨·, l⟩)) bytes)

#guard compile [] [tref "bytes"] [str none [97, 98]] (G := GT) ==
  "i32.const 97; i32.const 98; array.new_fixed $b2 2"
-- `"hé😀"` in UTF-8, built as UTF-16 code units (a surrogate pair for the emoji).
#guard compile [] [tref "ws"] [str (some "ws") [104, 0xC3, 0xA9, 0xF0, 0x9F, 0x98, 0x80]] (G := GT) ==
  "i32.const 104; i32.const 233; i32.const 55357; i32.const 56832; array.new_fixed $ws 4"
#guard compile [] [tref "chars"] [str (some "chars") [120]] (G := GT) == "i32.const 120; array.new_fixed $chars 1"
#guard compile [] [tref "bytes"] [str (some "bytes") [120]] (G := GT) == "i32.const 120; array.new_fixed $b2 1"
#guard compile [] [tref "ws"] [str none [122]] (G := GT) == "i32.const 122; array.new_fixed $ws 1"
#guard compile [] [tref "chars"] [str none [113]] (G := GT) == "i32.const 113; array.new_fixed $chars 1"
-- A string literal can only build an [i8] or [i16] array.
#guard rejects [] [tref "ints"] [str (some "ints") [120]] "a string builds an array of i8 or i16" (G := GT)
-- A string building an [i16] array must be a valid Unicode string.
#guard rejects [] [tref "ws"] [str (some "ws") [0xFF]] "this string is not valid Unicode" (G := GT)
-- Upstream synthesizes `<string>` when no such type is declared; that is the module lane's.
#guard rejects [] [] [e (.let_ [(none, none)] (some (str none [120])))]
  "not elaborated yet: this string needs the synthesized `<string>` type, which the module lane declares"
  (G := { types := TypeTable.ofRecTypes [def1 "ints" (.array ⟨true, .value .i32⟩)] })

/-! ## Segment-backed allocation and the array methods (`seg.wax`, `seg.wat`) -/

def segRecs : List RecType := recs ++ [
  def1 "ro" (.array ⟨false, .value .i32⟩),
  def1 "funcs" (.array ⟨true, .value (aref .func true)⟩),
  def1 "eqs" (.array ⟨true, .value (aref .eq true)⟩),
  def1 "i8ro" (.array ⟨false, .packed .i8⟩),
  def1 "hasLen" (.struct [fld "length" false (.value (aref .func true))])]
def GS : GCEnv := { G with types := TypeTable.ofRecTypes segRecs }

def meth (a : Instr Loc) (m : String) (args : List (Instr Loc)) : Instr Loc :=
  e (.call (e (.structGet a (id m))) args)
def seg (t s : String) (o n : Instr Loc) : Instr Loc := e (.arraySegment (some (id t)) (id s) o n)

#guard compile [("o", .i32), ("n", .i32)] [tref "bytes"] [seg "bytes" "d" (get "o") (get "n")] (G := GS) ==
  "local.get $o; local.get $n; array.new_data $bytes $d"
#guard compile [("n", .i32)] [tref "funcs"] [seg "funcs" "e" (int "0") (get "n")] (G := GS) ==
  "i32.const 0; local.get $n; array.new_elem $funcs $e"
#guard compile [("a", tref "ints")] [.i32] [meth (get "a") "length" []] (G := GS) ==
  "local.get $a; array.len"
#guard compile [("a", aref .array true)] [.i32] [meth (get "a") "length" []] (G := GS) ==
  "local.get $a; array.len"
#guard compile [("a", tref "ints"), ("v", .i32)] [] [meth (get "a") "fill" [int "0", get "v", int "4"]]
    (G := GS) == "local.get $a; i32.const 0; local.get $v; i32.const 4; array.fill $ints"
#guard compile [("a", tref "ints"), ("b", tref "ro")] []
    [meth (get "a") "copy" [int "1", get "b", int "0", int "2"]] (G := GS) ==
  "local.get $a; i32.const 1; local.get $b; i32.const 0; i32.const 2; array.copy $ints $ro"
#guard compile [("a", tref "bytes")] [] [meth (get "a") "init" [get "d", int "0", int "1", int "2"]]
    (G := GS) == "local.get $a; i32.const 0; i32.const 1; i32.const 2; array.init_data $bytes $d"
#guard compile [("a", tref "funcs")] [] [meth (get "a") "init" [get "e", int "0", int "0", int "1"]]
    (G := GS) == "local.get $a; i32.const 0; i32.const 0; i32.const 1; array.init_elem $funcs $e"

-- The reference compiler rejects each of these (`seg.wax` declarations).
-- The element type '&?func' is not compatible with the expected element type '&?eq'.
#guard rejects [("n", .i32)] [tref "eqs"] [seg "eqs" "e" (int "0") (get "n")]
  "the element type of the segment is not compatible with the array's" (G := GS)
-- The data segment 'nosuch' is not bound.
#guard rejects [("n", .i32)] [tref "bytes"] [seg "bytes" "nosuch" (int "0") (get "n")]
  "the data segment `nosuch` is not bound" (G := GS)
-- The element segment 'd' is not bound.
#guard rejects [("n", .i32)] [tref "funcs"] [seg "funcs" "d" (int "0") (get "n")]
  "the element segment `d` is not bound" (G := GS)
-- This array is immutable and cannot be assigned. (fill, copy, init)
#guard rejects [("a", tref "ro")] [] [meth (get "a") "fill" [int "0", int "1", int "2"]]
  "the array is immutable" (G := GS)
#guard rejects [("a", tref "ro"), ("b", tref "ints")] [] [meth (get "a") "copy" [int "0", get "b", int "0", int "1"]]
  "the array is immutable" (G := GS)
#guard rejects [("a", tref "i8ro")] [] [meth (get "a") "init" [get "d", int "0", int "0", int "1"]]
  "the array is immutable" (G := GS)
-- This expression has type 'float' / 'i64' but is expected to have type 'i32'.
#guard rejects [("a", tref "ints")] [] [meth (get "a") "fill" [int "0", e (.float "1.5"), int "2"]]
  "type mismatch" (G := GS)
#guard rejects [("a", tref "ints"), ("n", .i64)] [] [meth (get "a") "fill" [int "0", int "1", get "n"]]
  "type mismatch" (G := GS)
-- The source and destination array element types are incompatible.
#guard rejects [("a", tref "ints"), ("b", tref "bytes")] [] [meth (get "a") "copy" [int "0", get "b", int "0", int "1"]]
  "the source and destination array element types are incompatible" (G := GS)
-- The element type '&?func' is not compatible (init).
#guard rejects [("a", tref "eqs")] [] [meth (get "a") "init" [get "e", int "0", int "0", int "1"]]
  "the element type of the segment is not compatible with the array's" (G := GS)
-- This operation cannot be applied to a value of type '&?struct'.
#guard rejects [("a", aref .struct true)] [.i32] [meth (get "a") "length" []]
  "this operation cannot be applied to a value of this type" (G := GS)

/-- Whether `arrayMethod?` claims the call, and whether the store is as before. -/
def claimsMethod (params : List (String × ValType)) (i : Instr Loc) : Option (Bool × Bool) :=
  (Elab.run {} (do
    for (n, t) in params do bindLocal n (← fresh (.valtype ⟨t, none⟩)) l
    let before := (← (MonadState.get : ElabM State)).store.nodes.size
    let r ← arrayMethod? GS (dispatch GS) i
    return (r.isSome, (← (MonadState.get : ElabM State)).store.nodes.size == before))).toOption.map (·.1)

-- `a.length(1)` is not the method (upstream: "must be called with parentheses"), and a
-- struct declaring a field `length` makes `s.length()` an indirect call: both are left
-- to the calls lane, with the state restored.
#guard claimsMethod [("a", tref "ints")] (meth (get "a") "length" [int "1"]) == some (false, true)
#guard claimsMethod [("s", tref "hasLen")] (meth (get "s") "length" []) == some (false, true)
#guard claimsMethod [("a", tref "ints")] (meth (get "a") "length" []) == some (true, false)

/-! ### Memory, table and segment receivers are declined (the memory lane's) -/

/-- Whether the gc lane claims `i` in a module with table `t`, memory `m` and data `d`. -/
def gcClaims (i : Instr Loc) (locals : List String := []) : Option Bool :=
  let env : ModuleEnv :=
    { tables := [("t", AddrType.i32, (⟨true, .func⟩ : RefType))]
      memories := [("m", AddrType.i32, (none : Option Nat), false)]
      datas := ["d"] }
  (Elab.run env (do
    for n in locals do bindLocal n (← fresh (.valtype ⟨tref "ints", none⟩)) l
    let r ← (gcLane GS).run (hooksFor GS) i
    return r.isSome)).toOption.map (·.1)

#guard gcClaims (e (.arrayGet (get "t") (int "0"))) == some false
#guard gcClaims (e (.arraySet (get "t") (int "0") (e .null))) == some false
#guard gcClaims (meth (get "m") "fill" [int "0", int "0", int "1"]) == some false
#guard gcClaims (meth (get "d") "init" [int "0", int "0", int "1", int "1"]) == some false
-- A narrow memory read under a signed cast is the memory lane's too.
#guard gcClaims (scast (meth (get "m") "load8" [int "0"]) .i32 .signed) == some false
-- A local of the same name shadows the table: then it is an array access.
#guard gcClaims (e (.arrayGet (get "t") (int "0"))) ["t"] == some true

/-! ## Custom descriptors (`desc.wax`, `desc.wat`, compiled with `-X custom-descriptors`) -/

/-- A recursion group of named members. -/
def grp (ms : List (String × SubType)) : RecType := ms.map fun (n, s) => ⟨(id n, s), l⟩
def sub (t : CompType) (super : Option String := none) (final := true) (desc descr : Option String := none) :
    SubType := ⟨t, super.map id, final, desc.map id, descr.map id⟩

def descRecs : List RecType := [
  grp [("obj", sub (.struct [fld "x" false (.value .i32)]) (desc := some "obj_desc")),
       ("obj_desc", sub (.struct []) (descr := some "obj"))],
  grp [("dobj", sub (.struct [fld "y" true (.value .i64)]) (desc := some "dobj_desc")),
       ("dobj_desc", sub (.struct []) (descr := some "dobj"))],
  def1 "plain" (.struct [fld "z" false (.value .i32)])]
def GD : GCEnv := { types := TypeTable.ofRecTypes descRecs, customDescriptors := true }
def xref (n : String) (nullable := false) : ValType := .ref ⟨nullable, .exact (id n)⟩
def sdesc (d : Instr Loc) (fs : List (String × Instr Loc)) : Instr Loc :=
  e (.structDesc d (fs.map fun (n, v) => (id n, some v)))

#guard compile [("d", xref "obj_desc"), ("v", .i32)] [tref "obj"] [sdesc (get "d") [("x", get "v")]] (G := GD) ==
  "local.get $v; local.get $d; struct.new_desc $obj"
#guard compile [("d", xref "dobj_desc")] [tref "dobj"] [e (.structDefaultDesc (get "d"))] (G := GD) ==
  "local.get $d; struct.new_default_desc $dobj"
#guard compile [("d", xref "obj_desc")] [xref "obj"] [sdesc (get "d") [("x", int "1")]] (G := GD) ==
  "i32.const 1; local.get $d; struct.new_desc $obj"
#guard compile [("o", tref "obj")] [tref "obj_desc"] [e (.getDescriptor (get "o"))] (G := GD) ==
  "local.get $o; ref.get_desc $obj"
#guard compile [("o", xref "obj")] [xref "obj_desc"] [e (.getDescriptor (get "o"))] (G := GD) ==
  "local.get $o; ref.get_desc $obj"
#guard compile [("a", aref .any), ("d", tref "obj_desc")] [tref "obj"]
    [e (.castDesc (get "a") false (get "d"))] (G := GD) ==
  "local.get $a; local.get $d; ref.cast_desc_eq (ref $obj)"
#guard compile [("a", aref .any true), ("d", xref "obj_desc")] [xref "obj" true]
    [e (.castDesc (get "a") true (get "d"))] (G := GD) ==
  "local.get $a; local.get $d; ref.cast_desc_eq (ref null (exact $obj))"
#guard compile [("a", aref .any)] [xref "obj"] [cast (get "a") (xref "obj")] (G := GD) ==
  "local.get $a; ref.cast (ref (exact $obj))"
#guard compile [("a", aref .any)] [.i32] [e (.test (get "a") ⟨true, .exact (id "obj")⟩)] (G := GD) ==
  "local.get $a; ref.test (ref null (exact $obj))"
#guard compile [] [tref "dobj"] [sdesc (e (.struct (some (id "dobj_desc")) [])) [("y", int "5")]] (G := GD) ==
  "i64.const 5; struct.new $dobj_desc; struct.new_desc $dobj"

-- Rejected by the reference compiler as well.
-- Type mismatch: '(ref $obj_desc)' where '(ref null (exact $obj_desc))' is expected.
#guard rejects [("d", tref "obj_desc"), ("v", .i32)] [tref "obj"] [sdesc (get "d") [("x", get "v")]]
  "the descriptor of an allocation must have an exact type" (G := GD)
-- A type with a descriptor must be allocated with a descriptor.
#guard rejects [] [tref "obj"] [e (.struct (some (id "obj")) [(id "x", some (int "1"))])]
  "a type with a descriptor must be allocated with a descriptor: {descriptor(d) | …}" (G := GD)
#guard rejects [] [tref "obj"] [e (.structDefault (some (id "obj")))]
  "a type with a descriptor must be allocated with a descriptor: {descriptor(d) | …}" (G := GD)
-- This descriptor instruction requires a type that has a descriptor.
#guard rejects [("p", tref "plain")] [tref "obj_desc"] [e (.getDescriptor (get "p"))]
  "this descriptor instruction requires a type that has a descriptor" (G := GD)
#guard rejects [("d", tref "plain"), ("a", aref .any)] [tref "obj"] [e (.castDesc (get "a") false (get "d"))]
  "this descriptor instruction requires a type that has a descriptor" (G := GD)
-- This structure provides 2 (0) field(s) but 1 was/were expected.
#guard rejects [("d", xref "obj_desc")] [tref "obj"] [sdesc (get "d") [("x", int "1"), ("y", int "2")]]
  "the struct provides 2 fields, its type has 1" (G := GD)
#guard rejects [("d", xref "obj_desc")] [tref "obj"] [sdesc (get "d") []]
  "the struct provides 0 fields, its type has 1" (G := GD)
-- This uses the custom-descriptors feature, which is not enabled.
#guard rejects [("a", aref .any)] [.i32] [e (.test (get "a") ⟨true, .exact (id "obj")⟩)]
  "this uses the custom-descriptors feature, which is not enabled" (G := { GD with customDescriptors := false })
#guard rejects [("o", tref "obj")] [tref "obj_desc"] [e (.getDescriptor (get "o"))]
  "this uses the custom-descriptors feature, which is not enabled" (G := { GD with customDescriptors := false })

/-! ## The reference part of `br_on_cast` (`boc.wax`, `boc.wat`)

The source and target immediates the reference compiler writes for
`br_on_cast 'l t e` / `br_on_cast_fail 'l t e`, from `castBranch` (the least upper
bound of the operand's type and the target) and `castBranchImmediates`. -/

def bocTypes : TypeTable := TypeTable.ofRecTypes (recs ++ [def1 "other" (.struct [fld "q" false (.value .i32)]) none false])

def boc (op : InferredType) (t : RefType) : String :=
  match Elab.run {} (castBranch { types := bocTypes } l op t) with
  | .ok ((src, _), _) =>
    let (a, b) := castBranchImmediates (fun x => x) (some (.ref src)) t
    showRef a ++ " " ++ showRef b
  | .error d => d.message
def rt (n : String) (nullable := false) : RefType := ⟨nullable, .type_ (id n)⟩
def opT (r : RefType) : InferredType := .valtype ⟨.ref r, none⟩

#guard boc (opT (rt "point" true)) (rt "point3") == "(ref null $point) (ref $point3)"
#guard boc (opT (rt "point3")) (rt "point3") == "(ref $point3) (ref $point3)"
#guard boc (opT (rt "other" true)) (rt "point3") == "structref (ref $point3)"
#guard boc (opT ⟨false, .any⟩) (rt "point") == "(ref any) (ref $point)"
#guard boc .null (rt "point3" true) == "(ref null $point3) (ref null $point3)"
#guard boc (opT (rt "point3" true)) (rt "other" true) == "structref (ref null $other)"
-- The residual: `diff(&?point, &point3)` keeps the null, `diff(&?point, &?point3)` does not.
#guard diffRef (rt "point" true) (rt "point3") == rt "point" true
#guard diffRef (rt "point" true) (rt "point3" true) == rt "point"
-- Across hierarchies there is no source: an invalid cast.
#guard boc (opT ⟨false, .extern⟩) (rt "point") == "this value cannot be cast to the target type"

/-! ## The reference join of a block (`join.wax`, `join.wat`)

The type of `let x = if c { a; } else { b; };` is the join of the two branches; the
reference compiler declares `x` at it. `j5` (`&point3` with `&extern`) is rejected. -/

def joinT (a b : InferredType) : String :=
  match Elab.run {} (do
      let ca ← fresh a
      let cb ← fresh b
      match ← joinRef? { types := bocTypes } l ca cb with
      | some c => match ← getT c with
        | .valtype ⟨.ref r, _⟩ => return showRef (refType (fun x => x) r)
        | _ => return "?"
      | none => return "none") with
  | .ok (r, _) => r
  | .error d => d.message

#guard joinT (opT (rt "point3")) (opT (rt "other" true)) == "structref"
#guard joinT (opT (rt "point3")) (opT (rt "point")) == "(ref $point)"
#guard joinT (opT (rt "point3")) .null == "(ref null $point3)"
#guard joinT (opT (rt "point3")) (opT ⟨false, .i31⟩) == "(ref eq)"
#guard joinT (opT (rt "point3")) (opT ⟨false, .extern⟩) == "the branches of this construct have different types"
-- Two numbers are not the gc lane's join.
#guard joinT (.valtype ⟨.i32, none⟩) .number == "none"

/-! ## Branches on references, end to end (`boc.wax`, `brnull.wax`)

Since #7730's ownership decision, `br_on_null`, `br_on_non_null`, `br_on_cast*` and
`br_on_cast_desc_eq*` are the gc lane's, with the label side through the shared
`deliver`. These run inside the control lane's labelled blocks. -/

def blk (lbl : String) (results : List ValType) (body : List (Instr Loc)) : Instr Loc :=
  e (.block (some (id lbl)) ⟨[], results⟩ ⟨body, l⟩)
def drop_ (v : Instr Loc) : Instr Loc := e (.let_ [(none, none)] (some v))
def let1 (x : String) (t : Option ValType) (v : Instr Loc) : Instr Loc := e (.let_ [(some (id x), t)] (some v))
def bocT (n : String) (nullable := false) : ValType := tref n nullable
def GB : GCEnv := { types := bocTypes }

#guard compile [("p", bocT "point" true)] [bocT "point3"]
    [blk "l" [bocT "point3"] [drop_ (e (.brOnCast (id "l") (rt "point3") (get "p"))), e .unreachable]] (G := GB) ==
  "block $l [local.get $p; br_on_cast $l (ref null $point) (ref $point3); drop; unreachable]"
#guard compile [("p", bocT "point3")] [bocT "point3"]
    [blk "l" [bocT "point3"] [drop_ (e (.brOnCast (id "l") (rt "point3") (get "p"))), e .unreachable]] (G := GB) ==
  "block $l [local.get $p; br_on_cast $l (ref $point3) (ref $point3); drop; unreachable]"
#guard compile [("p", bocT "other" true)] [bocT "point3"]
    [blk "l" [bocT "point3"] [drop_ (e (.brOnCast (id "l") (rt "point3") (get "p"))), e .unreachable]] (G := GB) ==
  "block $l [local.get $p; br_on_cast $l structref (ref $point3); drop; unreachable]"
#guard compile [("p", aref .any)] [aref .any]
    [blk "l" [aref .any] [drop_ (e (.brOnCastFail (id "l") (rt "point") (get "p"))), e .unreachable]] (G := GB) ==
  "block $l [local.get $p; br_on_cast_fail $l (ref any) (ref $point); drop; unreachable]"
#guard compile [] [bocT "point3" true]
    [blk "l" [bocT "point3" true] [drop_ (e (.brOnCast (id "l") (rt "point3" true) (e .null))), e .unreachable]] (G := GB) ==
  "block $l [ref.null $point3; br_on_cast $l (ref null $point3) (ref null $point3); drop; unreachable]"
#guard compile [("p", bocT "point3" true)] [aref .struct true]
    [blk "l" [aref .struct true] [drop_ (e (.brOnCast (id "l") (rt "other" true) (get "p"))), e .unreachable]] (G := GB) ==
  "block $l [local.get $p; br_on_cast $l structref (ref null $other); drop; unreachable]"
-- The common source is eq. The explicit cast must still trap for an i31.
#guard
  let v := cast (get "p") (aref .struct)
  let t : RefType := ⟨false, .i31⟩
  let test (op : InstrDesc Loc) (result : ValType) (name : String) :=
    compile [("p", aref .any true)] [result]
      [blk "l" [result] [drop_ (e op), e .unreachable]] (G := GB) ==
      "block $l [local.get $p; ref.cast (ref struct); " ++ name ++ " $l (ref eq) (ref i31); drop; unreachable]"
  test (.brOnCast (id "l") t v) (aref .i31) "br_on_cast" &&
  test (.brOnCastFail (id "l") t v) (aref .eq) "br_on_cast_fail"
-- WAX expands an alias from the contextual result type.
#guard
  let v := cast (get "p") (.alias (id "s"))
  let op := e (.brOnCast (id "l") ⟨false, .i31⟩ v)
  compile [("p", aref .any true)] [aref .i31]
    [blk "l" [aref .i31] [drop_ op, e .unreachable]] { aliases := [("s", aref .struct)] } GB ==
    "block $l [local.get $p; ref.cast (ref eq); br_on_cast $l (ref eq) (ref i31); drop; unreachable]"
-- The generated source is nullable. The typed null branch still leaves
-- a non-null reference and the cast delivers an i31 to its binding.
#guard (Elab.run {} (do
  bindLocal "v" (← fresh (vt (aref .any true))) l
  let pats := [MatchPattern.matchNull, .matchCast (some (id "n")) ⟨false, .i31⟩]
  let arms := pats.map fun p => (p, Located.mk [e .unreachable] l)
  let r ← dispatch G (e (.match_ (get "v") arms ⟨[], l⟩))
  let .sequence [outer] := r.desc | return false
  let .block _ _ body := outer.desc | return false
  let .let_ [(some _, some _)] (some blk) := (body.desc.headD outer).desc | return false
  let .block _ _ inner := blk.desc | return false
  let .block _ _ nil := (inner.desc.headD outer).desc | return false
  let .let_ _ (some test) := (nil.desc.headD outer).desc | return false
  let .brOnCast _ _ source := test.desc | return false
  let .sequence [branch] := source.desc | return false
  let .brOnNull _ v := branch.desc | return false
  return (← one source) == (← one v) && (← getT (← one source)) == vt (aref .any true) &&
    (← getT (← one branch)) == vt (aref .any) && (← getT (← one test)) == vt (aref .any) &&
    (← getT (← one blk)) == vt (aref .i31))).toOption.any (·.1)
-- `brnull.wax`: the fall-through of `br_on_null` is non-null (`$q : (ref $point)`).
#guard compile [("p", bocT "point" true)] [.i32]
    [blk "l" [] [let1 "q" none (e (.brOnNull (id "l") (get "p"))),
       e (.return_ (some (e (.structGet (get "q") (id "x")))))], int "0"] (G := GB) ==
  "block $l [local.get $p; br_on_null $l; local.set $q; local.get $q; struct.get $point $x; return]; i32.const 0"
#guard compile [("p", bocT "point" true)] [bocT "point"]
    [blk "l" [bocT "point"] [e (.brOnNonNull (id "l") (get "p")), e .unreachable]] (G := GB) ==
  "block $l [local.get $p; br_on_non_null $l; unreachable]"
-- Rejected: the label expects `&point3`, but `br_on_non_null` delivers `&point`.
#guard rejects [("p", bocT "point" true)] [bocT "point3"]
    [blk "l" [bocT "point3"] [e (.brOnNonNull (id "l") (get "p")), e .unreachable]] "type mismatch" (G := GB)
-- Rejected: `br_on_null` of a number.
#guard rejects [("x", .i32)] []
    [blk "l" [] [drop_ (e (.brOnNull (id "l") (get "x")))]] "expected a reference" (G := GB)

-- `brdesc.wax` (`-X custom-descriptors`): the target comes from the descriptor operand,
-- the source is the operand's own type.
#guard compile [("a", aref .any), ("d", xref "obj_desc")] [xref "obj"]
    [blk "l" [xref "obj"] [drop_ (e (.brOnCastDescEq (id "l") false (get "a") (get "d"))), e .unreachable]]
    (G := GD) (L := { describes := [("obj_desc", "obj"), ("dobj_desc", "dobj")] }) ==
  "block $l [local.get $a; local.get $d; br_on_cast_desc_eq $l (ref any) (ref (exact $obj)); drop; unreachable]"
#guard compile [("a", aref .any true), ("d", tref "obj_desc")] [aref .any true]
    [blk "l" [aref .any true] [drop_ (e (.brOnCastDescEqFail (id "l") true (get "a") (get "d"))), e .unreachable]]
    (G := GD) (L := { describes := [("obj_desc", "obj"), ("dobj_desc", "dobj")] }) ==
  "block $l [local.get $a; local.get $d; br_on_cast_desc_eq_fail $l anyref (ref null $obj); drop; unreachable]"

/-! ## Iso-recursive type equality

`a` and `b` below are distinct names for one type, so upstream accepts `&a` where `&b`
is expected; `c` differs in mutability. Self-recursive `l1`, `l2` are equal too. -/

def eqTypes : TypeTable := TypeTable.ofRecTypes [
  def1 "a" (.struct [fld "x" false (.value .i32)]),
  def1 "b" (.struct [fld "x" false (.value .i32)]),
  def1 "c" (.struct [fld "x" true (.value .i32)]),
  def1 "l1" (.struct [fld "next" false (.value (tref "l1" true))]),
  def1 "l2" (.struct [fld "next" false (.value (tref "l2" true))]),
  def1 "w1" (.struct [fld "p" false (.value (tref "a"))]),
  def1 "w2" (.struct [fld "p" false (.value (tref "b"))]),
  def1 "w3" (.struct [fld "p" false (.value (tref "c"))])]

#guard eqTypes.equiv "a" "b" && !eqTypes.equiv "a" "c"
#guard eqTypes.equiv "l1" "l2" && !eqTypes.equiv "l1" "a"
#guard eqTypes.equiv "w1" "w2" && !eqTypes.equiv "w1" "w3"
#guard eqTypes.refSub ⟨false, .type_ (id "a")⟩ ⟨true, .type_ (id "b")⟩
#guard eqTypes.heapSub (.type_ (id "a")) .struct && !eqTypes.heapSub (.type_ (id "a")) .array
#guard eqTypes.heapSub .none (.type_ (id "a")) && !eqTypes.heapSub .noFunc (.type_ (id "a"))
/-! ### Mutually recursive groups (`iso-types.wax`, verdicts in `iso.expected`)

Each pair below is `fn f(v: &A) -> &B { v; }` over the declarations of
`iso-types.wax`; `iso.sh` records the reference compiler's verdict. The pairs
discriminate iso-recursive equality from weaker or stronger notions:
* `a1`/`a2`, `b1`/`b2`: equal groups, member by member;
* `a1`/`b3` accepted but `a1`/`a3` rejected: `rec {b3; a3}` is the same group as
  `rec {a1; b1}` with the names swapped, so equality follows the position;
* `s`/`a1` rejected both ways: a one-member group is not a two-member group, even
  though the two unroll to the same infinite tree (equi-recursive equality would
  accept them);
* `a1`/`a4`: one member differs;
* `w1`/`w2`: a reference outside the group compares by equality of its target;
* `c1`/`p2`: declared subtyping passes through equal supertypes;
* `p2`/`f1`: finality is part of the type. -/

def isoRecs : List RecType := [
  grp [("a1", sub (.struct [fld "n" false (.value (tref "b1" true))])),
       ("b1", sub (.struct [fld "n" false (.value (tref "a1" true))]))],
  grp [("a2", sub (.struct [fld "n" false (.value (tref "b2" true))])),
       ("b2", sub (.struct [fld "n" false (.value (tref "a2" true))]))],
  grp [("b3", sub (.struct [fld "n" false (.value (tref "a3" true))])),
       ("a3", sub (.struct [fld "n" false (.value (tref "b3" true))]))],
  def1 "s" (.struct [fld "n" false (.value (tref "s" true))]),
  grp [("a4", sub (.struct [fld "n" false (.value (tref "b4" true))])),
       ("b4", sub (.struct [fld "n" false (.value (tref "a4" true)), fld "m" false (.value .i32)]))],
  def1 "w1" (.struct [fld "p" false (.value (tref "a1"))]),
  def1 "w2" (.struct [fld "p" false (.value (tref "a2"))]),
  def1 "p1" (.struct [fld "x" false (.value .i32)]) none false,
  def1 "c1" (.struct [fld "x" false (.value .i32)]) (some "p1"),
  def1 "p2" (.struct [fld "x" false (.value .i32)]) none false,
  def1 "f1" (.struct [fld "x" false (.value .i32)])]
def GI : GCEnv := { types := TypeTable.ofRecTypes isoRecs }

/-- The verdict on `fn f(v: &a) -> &b { v; }`, as `iso.sh` prints it. -/
def iso (a b : String) : String :=
  s!"{a} -> {b}: " ++
    if compile [("v", tref a)] [tref b] [get "v"] (G := GI) == "local.get $v" then "accept" else "reject"

-- The flat table of `ModuleEnv.types` regroups these declarations exactly.
def flatten (rs : List RecType) : List (String × SubType) := rs.flatMap (·.map fun m => (m.desc.1.desc, m.desc.2))
#guard ((TypeTable.ofFlat (flatten isoRecs)).map fun d => (d.name, d.group, d.pos)) ==
  ((TypeTable.ofRecTypes isoRecs).map fun d => (d.name, d.group, d.pos))
#guard ((TypeTable.ofFlat (flatten descRecs)).map fun d => (d.name, d.group, d.pos)) ==
  ((TypeTable.ofRecTypes descRecs).map fun d => (d.name, d.group, d.pos))
-- What the flat table cannot recover: a `rec` group with no forward reference.
#guard ((TypeTable.ofFlat (flatten [grp [("u", sub (.struct [])), ("v", sub (.struct []))]])).map (·.group)) == [0, 1]

-- The lines of `iso.expected`, in order.
#guard [iso "a1" "a2", iso "b1" "b2", iso "a1" "b3", iso "a1" "a3", iso "s" "a1", iso "a1" "s",
    iso "a1" "a4", iso "w1" "w2", iso "c1" "p2", iso "p2" "f1"] ==
  ["a1 -> a2: accept", "b1 -> b2: accept", "a1 -> b3: accept", "a1 -> a3: reject",
   "s -> a1: reject", "a1 -> s: reject", "a1 -> a4: reject", "w1 -> w2: accept",
   "c1 -> p2: accept", "p2 -> f1: reject"]

/-! ### Type indices are kept as written (`iso.wax`, `iso.wat`)

Equal types are interchangeable for typing, but the lowering never replaces a name
by an equal one: each immediate is the name written in the source, or, for an
omitted name, the one the typer resolved. -/

#guard compile [] [tref "a2"] [e (.struct (some (id "a1")) [(id "n", some (e .null))])] (G := GI) ==
  "ref.null $b1; struct.new $a1"
#guard compile [("v", aref .any)] [tref "a1"] [cast (get "v") (tref "a2")] (G := GI) ==
  "local.get $v; ref.cast (ref $a2)"
#guard compile [("v", tref "a2")] [tref "b2" true] [e (.structGet (get "v") (id "n"))] (G := GI) ==
  "local.get $v; struct.get $a2 $n"
#guard compile [] [tref "w2"] [e (.struct none [(id "p", some (e (.struct (some (id "a1"))
    [(id "n", some (e .null))])))])] (G := GI) ==
  "ref.null $b1; struct.new $a1; struct.new $w2"

/-! ### Validity of the type section (`typedefs.txt`, verdicts in `typedefs.expected`)

`TypeTable.checkDefs` on each type section of `typedefs.txt`, against the reference
compiler's first error (or `ok`), line by line. -/

def sf (n : String) (m : Bool) (t : ValType) : Located (Ident × FieldType) := fld n m (.value t)
def open_ (t : CompType) (super : Option String := none) (desc descr : Option String := none) : SubType :=
  sub t super false desc descr
def fnT (ps rs : List ValType) : CompType := .func ⟨ps.map fun p => ⟨(none, p), l⟩, rs⟩
def verdict (rs : List RecType) : String :=
  match (TypeTable.ofRecTypes rs).checkDefs with
  | some (_, m) => m
  | none => "ok"
def one (n : String) (s : SubType) : RecType := grp [(n, s)]

#guard [
  verdict [one "a" (open_ (.struct [sf "x" false .i32])),
           one "b" (sub (.struct [sf "x" false .i32, sf "y" false .i64]) (some "a"))],
  verdict [one "a" (open_ (.struct [sf "x" false .i32])), one "b" (sub (.struct [sf "x" false .i64]) (some "a"))],
  verdict [one "a" (open_ (.struct [sf "x" true .i32])), one "b" (sub (.struct [sf "x" false .i32]) (some "a"))],
  verdict [one "a" (open_ (.struct [sf "x" false (aref .any true)])),
           one "b" (sub (.struct [sf "x" false (aref .eq true)]) (some "a"))],
  verdict [one "a" (open_ (.struct [sf "x" true (aref .any true)])),
           one "b" (sub (.struct [sf "x" true (aref .eq true)]) (some "a"))],
  verdict [one "a" (sub (.struct [sf "x" false .i32])), one "b" (sub (.struct [sf "x" false .i32]) (some "a"))],
  verdict [one "a" (open_ (.struct [sf "x" false .i32, sf "y" false .i32])),
           one "b" (sub (.struct [sf "x" false .i32]) (some "a"))],
  verdict [one "a" (open_ (fnT [aref .eq] [aref .any true])), one "b" (sub (fnT [aref .any true] [aref .eq]) (some "a"))],
  verdict [one "a" (open_ (fnT [aref .any true] [aref .eq])), one "b" (sub (fnT [aref .eq] [aref .any true]) (some "a"))],
  verdict [one "a" (open_ (.array ⟨false, .value .i32⟩)), one "b" (sub (.array ⟨false, .value .i64⟩) (some "a"))],
  verdict [one "a" (open_ (.struct [])), one "b" (sub (.array ⟨false, .value .i32⟩) (some "a"))],
  verdict [grp [("b", sub (.struct []) (some "a")), ("a", open_ (.struct []))]],
  verdict [one "ft" (sub (fnT [] [])), one "k" (sub (.cont (id "ft")))],
  verdict [one "s" (sub (.struct [])), one "k" (sub (.cont (id "s")))],
  verdict [grp [("a", sub (.struct []) (desc := some "b")), ("b", sub (.struct []))]],
  verdict [grp [("a", sub (fnT [] []) (desc := some "b")), ("b", sub (.struct []) (descr := some "a"))]],
  verdict [grp [("a", open_ (.struct []) (desc := some "b")), ("b", sub (.struct []) (descr := some "a"))]],
  verdict [grp [("a", open_ (.struct [])), ("b", open_ (.struct []) (some "a") (desc := some "b_desc")),
                ("b_desc", open_ (.struct []) (descr := some "b"))]],
  verdict [grp [("a", open_ (.struct []) (desc := some "a_desc")), ("a_desc", open_ (.struct []) (descr := some "a")),
                ("b", open_ (.struct []) (some "a"))]],
  verdict [grp [("a", open_ (.struct []) (desc := some "ad")), ("ad", open_ (.struct []) (descr := some "a")),
                ("b", open_ (.struct []) (some "a") (desc := some "bd")),
                ("bd", open_ (.struct []) (some "ad") (descr := some "b"))]],
  verdict [one "d" (sub (.struct [])), one "a" (sub (.struct []) (desc := some "d"))],
  verdict [grp [("b", sub (.struct []) (descr := some "a")), ("a", sub (.struct []) (desc := some "b"))]]] ==
  ["ok", "This type is not a valid subtype of 'a'.", "This type is not a valid subtype of 'a'.", "ok",
   "This type is not a valid subtype of 'a'.",
   "The type 'a' is final and cannot be extended; declare it 'open'.",
   "This type is not a valid subtype of 'a'.", "ok", "This type is not a valid subtype of 'a'.",
   "This type is not a valid subtype of 'a'.", "This type is not a valid subtype of 'a'.",
   "The type 'a' is not bound.", "ok", "Expected function type.",
   "The descriptor of this type does not describe it back.", "A descriptor type must be a struct type.",
   "A type and its descriptor must both be 'open', or neither.",
   "This type is not a valid subtype of 'a'.", "This type is not a valid subtype of 'a'.", "ok",
   "The descriptor type must be in the same recursion group.",
   "A described type must be declared before its descriptor."]

/-! ### The synthesized type of an inline signature equals an equal declared type

`custom-descriptors/exact-imports`: `fn rh() -> &!gt { h; }` with `h` imported as
`fn h!(x: i32) -> i64`. The value has type `&!<func:h>`, which is `&!gt` when both are in
the table: `equiv` compares structure, not names, and ignores parameter names. -/

def impTypes : TypeTable := TypeTable.ofFlat [
  ("gt", sub (.func ⟨[⟨(some (id "y"), .i32), l⟩], [.i64]⟩)),
  ("<func:h>", sub (.func ⟨[⟨(some (id "x"), .i32), l⟩], [.i64]⟩))]
#guard impTypes.refSub ⟨false, .exact (id "<func:h>")⟩ ⟨false, .exact (id "gt")⟩
-- Without `<func:h>` in the table the name is unknown, and nothing is equal to it.
#guard !(TypeTable.ofFlat [("gt", sub (.func ⟨[⟨(none, .i32), l⟩], [.i64]⟩))]).refSub
  ⟨false, .exact (id "<func:h>")⟩ ⟨false, .exact (id "gt")⟩

-- Declared subtyping is transitive along the chain, and `exact` is invariant.
#guard types.heapSub (.type_ (id "point3")) (.type_ (id "point"))
#guard !types.heapSub (.type_ (id "point")) (.type_ (id "point3"))
#guard types.heapSub (.exact (id "point3")) (.type_ (id "point"))
#guard !types.heapSub (.exact (id "point3")) (.exact (id "point"))
#guard !types.heapSub (.type_ (id "point3")) (.exact (id "point3"))

/-! ### Check mode's syntactic guard agrees with `construct?`

`elabChecked?` declines every form that `constructForm` rejects, without entering the partial
`construct?`. The guard is faithful exactly when `construct?` claims (`some`) precisely the
`constructForm` forms. Below, every `InstrDesc` constructor is compared, in check position
against `i32` and against a struct type. -/

def eblk : Located (List (Instr Loc)) := ⟨[], l⟩
def ft0 : FuncType := ⟨[], []⟩
def allForms : List (InstrDesc Loc) := [
  -- The recognized forms: allocations.
  .struct (some (id "point")) [(id "x", some (int "1")), (id "y", some (int "2"))],
  .struct none [], .structDefault (some (id "point")), .structDefault none,
  .structDesc (get "d") [], .structDefaultDesc (get "d"), .string none [104, 105],
  .string (some (id "bytes")) [], .arraySegment (some (id "bytes")) (id "d") (int "0") (int "1"),
  .array (some (id "bytes")) (int "0") (int "1"), .array none (int "0") (int "1"),
  .arrayDefault (some (id "bytes")) (int "1"), .arrayFixed (some (id "bytes")) [int "1"],
  .arrayFixed none [],
  -- Every other constructor.
  .block none ft0 eblk, .loop none ft0 eblk, .while_ none (get "c") none eblk,
  .if_ none ft0 (get "c") eblk none, .tryTable none ft0 [] eblk, .try_ none ft0 eblk [] none,
  .tryCatch none ft0 eblk [], .unreachable, .nop, .hole, .null, .get (id "x"),
  .path (id "m") (id "x"), .set (id "x") none (int "1"), .tee (id "x") (int "1"),
  .call (get "f") [int "1"], .tailCall (get "f") [], .labelled (id "a") (int "1"), .char 'a',
  .int "1", .float "1.0", .cast (int "1") (.valtype .i64), .castDesc (get "p") false (get "d"),
  .test (get "p") ⟨true, .eq⟩, .nonNull (get "p"), .structGet (get "p") (id "x"),
  .getDescriptor (get "p"), .structSet (get "p") (id "x") (int "1"),
  .arrayGet (get "a") (int "0"), .arraySet (get "a") (int "0") (int "1"),
  .binOp ⟨.add, l⟩ (int "1") (int "2"), .unOp ⟨.neg, l⟩ (get "x"), .let_ [] none,
  .br (id "b") none, .brIf (id "b") (get "c"), .brTable [id "b"] (get "c"),
  .dispatch (get "c") [] (id "b") [], .match_ (get "p") [] eblk, .brOnNull (id "b") (get "p"),
  .brOnNonNull (id "b") (get "p"), .brOnCast (id "b") ⟨true, .eq⟩ (get "p"),
  .brOnCastFail (id "b") ⟨true, .eq⟩ (get "p"),
  .brOnCastDescEq (id "b") false (get "p") (get "d"),
  .brOnCastDescEqFail (id "b") false (get "p") (get "d"), .throw (id "t") [],
  .throwRef (get "x"), .contNew (id "k") (get "f"), .contBind (id "k") (id "k2") [],
  .suspend (id "t") [], .resume (id "k") [] [], .resumeThrow (id "k") (id "t") [] [],
  .resumeThrowRef (id "k") [] [], .switch (id "k") (id "t") [], .on (get "x") [],
  .return_ none, .sequence [], .select (get "c") (int "1") (int "2"),
  .ifAnnotation (.var ⟨"x", l⟩) eblk none]

-- 14 samples of the 9 allocation constructors, and one of each of the 58 other constructors
-- (`InstrDesc` has 67).
#guard (allForms.filter constructForm).length == 14
#guard allForms.length == 72
-- `construct?` claims exactly the `constructForm` forms, in check position and in synthesis.
#guard allForms.all fun d =>
  (construct? G (dispatch G) (some ⟨.i32, none⟩) (e d)).isSome == constructForm d &&
  (construct? G (dispatch G) (some ⟨tref "point", none⟩) (e d)).isSome == constructForm d &&
  (construct? G (dispatch G) none (e d)).isSome == constructForm d
-- So the guarded check mode claims the same forms as `construct?`.
#guard allForms.all fun d =>
  (elabChecked? G (dispatch G) ⟨.i32, none⟩ (e d)).isSome ==
    (construct? G (dispatch G) (some ⟨.i32, none⟩) (e d)).isSome

/-! ## Stack holes in struct literals (`Elab.GC.structHoles`; fixtures `tests/wax-full/gc/holes`)

A struct literal's holes take their values in the **declared** field order, as upstream
types and emits the fields, and an emitted field (or pun) declared before a hole is
rejected. These bodies run through the shared `elabFuncWith` (its `seqWith` binds the
statement's holes) and the lowering. `holes.sh` checks each case against wax v0.3.0: the
accepted ones give byte-identical binaries, the rejected ones are rejected by both.

`emitted_first` (an emitted field written before a hole declared first) is pinned last: it was
rejected while `seqWith`'s statement-wide `before_hole` check ran in source order. -/

def holeT (s : String) : Ident := id s
/-- A hole at its own source location (`seqWith` binds holes by location). -/
def hh (n : Nat) : Instr Loc := .mk .hole ⟨1000 + n, 1001 + n⟩ {}
def fv (n : String) (v : Instr Loc) : Ident × Option (Instr Loc) := (id n, some v)
def pn (n : String) : Ident × Option (Instr Loc) := (id n, none)
def lit (t : Option String) (fs : List (Ident × Option (Instr Loc))) : Instr Loc :=
  e (.struct (t.map id) fs)
def flt (s : String) : Instr Loc := e (.float s)
def as64 (v : Instr Loc) : Instr Loc := e (.cast v (.valtype .i64))

def holeRecs : List RecType := [
  def1 "S" (.struct [fld "x" false (.value .i32), fld "y" false (.value .f64)]),
  def1 "P" (.struct [fld "a" false (.value .i32), fld "b" false (.value .i32)]),
  def1 "Q" (.struct [fld "c" false (.value .i32), fld "d" false (.value .i64)]),
  def1 "A" (.struct [fld "m" false (.value .i32), fld "n" false (.value .i64)]),
  def1 "B" (.struct [fld "n" false (.value .i64), fld "m" false (.value .i32)]),
  def1 "In" (.struct [fld "p" false (.value .i32), fld "q" false (.value .f32)]),
  def1 "Out" (.struct [fld "j" false (.value .i64), fld "i" false (.value (tref "In"))]),
  def1 "Out2" (.struct [fld "i" false (.value (tref "In")), fld "j" false (.value .i64)]),
  def1 "Y" (.struct [fld "y" false (.value .i32), fld "x" false (.value .i32)]),
  def1 "Out3" (.struct [fld "j" false (.value .i64), fld "k" false (.value .i32),
    fld "i" false (.value (tref "In"))])]
def GH : GCEnv := { types := TypeTable.ofRecTypes holeRecs }

def showH : TInstr → String
  | .const (.f64 s) => "f64.const " ++ s | .const (.f32 s) => "f32.const " ++ s
  | .binOp (.i32 .add) => "i32.add" | .binOp (.i32 .sub) => "i32.sub"
  | i => showI i

/-- A function body through the shared `elabFuncWith` (holes bound by `seqWith`). -/
def seqRun (params : List (String × ValType)) (results : List ValType) (body : List (Instr Loc))
    (G : GCEnv := GH) : Except Diag (List TypedInstr × Store) :=
  Elab.run {} (elabFuncWith (cfgFor G) (params.map fun (n, t) => (some (id n), t)) results body l)

def compileSeq (params : List (String × ValType)) (results : List ValType) (body : List (Instr Loc))
    (G : GCEnv := GH) : String :=
  match seqRun params results body G with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    let st0 : LState := params.foldl (fun s (n, _) =>
      let (w, ns) := s.ns.add n; { s with ns, locals := (n, w) :: s.locals }) {}
    match ((typed.mapM (lowerD L)).run ⟨store, infoOf G.types⟩).run st0 with
    | .ok (code, _) => "; ".intercalate (code.flatten.map showH)
    | .error m => "lower error: " ++ m

def rejectsSeq (params : List (String × ValType)) (results : List ValType) (body : List (Instr Loc))
    (msg : String) (G : GCEnv := GH) : Bool :=
  compileSeq params results body G == "elab error: " ++ msg

def beforeHoleMsg : String := "This expression occurs before a hole `_`."

-- `reorder`: two holes of distinct types written in reverse order (`x : i32` takes `1`).
#guard compileSeq [] [tref "S"] [int "1", flt "2.0", let1 "s" none (lit (some "S") [fv "y" (hh 4), fv "x" (hh 5)]),
    get "s"] == "i32.const 1; f64.const 2.0; struct.new $S; local.set $s; local.get $s"
-- `mismatch`: the same literal with the values swapped is a type error (it was accepted, and
-- lowered to an ill-typed `struct.new`).
#guard rejectsSeq [] [tref "S"] [flt "2.0", int "1", let1 "s" none (lit (some "S") [fv "y" (hh 6), fv "x" (hh 7)]),
    get "s"] "type mismatch"
-- `inferred`: the type from the field set.
#guard compileSeq [] [tref "Q"] [int "1", as64 (int "2"), let1 "q" none (lit none [fv "d" (hh 8), fv "c" (hh 9)]),
    get "q"] == "i32.const 1; i64.const 2; struct.new $Q; local.set $q; local.get $q"
#guard rejectsSeq [] [tref "Q"] [as64 (int "2"), int "1", let1 "q" none (lit none [fv "d" (hh 10), fv "c" (hh 11)]),
    get "q"] "type mismatch"
-- `expected_a`/`expected_b`: an ambiguous field set takes the annotation's declared order.
#guard compileSeq [] [tref "A"] [int "1", as64 (int "2"),
    let1 "s" (some (tref "A")) (lit none [fv "n" (hh 12), fv "m" (hh 13)]), get "s"] ==
  "i32.const 1; i64.const 2; struct.new $A; local.set $s; local.get $s"
#guard rejectsSeq [] [tref "A"] [as64 (int "2"), int "1",
    let1 "s" (some (tref "A")) (lit none [fv "n" (hh 14), fv "m" (hh 15)]), get "s"] "type mismatch"
#guard compileSeq [] [tref "B"] [as64 (int "2"), int "1",
    let1 "s" (some (tref "B")) (lit none [fv "n" (hh 16), fv "m" (hh 17)]), get "s"] ==
  "i64.const 2; i32.const 1; struct.new $B; local.set $s; local.get $s"
-- `nested`: an inner literal reordered inside an outer one (`j` 3, `p` 1, `q` 2.5).
#guard compileSeq [] [tref "Out"] [as64 (int "3"), int "1", cast (flt "2.5") .f32,
    let1 "o" none (lit (some "Out") [fv "j" (hh 18), fv "i" (lit (some "In") [fv "q" (hh 19), fv "p" (hh 20)])]), get "o"] ==
  "i64.const 3; i32.const 1; f32.const 2.5; struct.new $In; struct.new $Out; local.set $o; local.get $o"
-- `in_order`, `pun_after`: source order equal to the declared one, a pun after the hole.
#guard compileSeq [] [tref "P"] [int "1", int "2", lit (some "P") [fv "a" (hh 22), fv "b" (hh 23)]] ==
  "i32.const 1; i32.const 2; struct.new $P"
#guard compileSeq [("b", .i32)] [tref "P"] [int "1", lit (some "P") [pn "b", fv "a" (hh 24)]] ==
  "i32.const 1; local.get $b; struct.new $P"
-- `sibling`: a hole of the statement outside the struct keeps the deepest value.
#guard compileSeq [] [.i32] [int "5", int "1", int "2",
    e (.binOp ⟨.add, l⟩ (hh 26) (e (.structGet (lit (some "P") [fv "b" (hh 27), fv "a" (hh 28)]) (id "a"))))] ==
  "i32.const 5; i32.const 1; i32.const 2; struct.new $P; struct.get $P $a; i32.add"

/-- The stack-value cell a field's hole of the trailing literal was bound to, and the cells of
the body's leading statements: `values` checks that `a` takes `10` and `b` takes `20`. -/
def holeCells (body : List (Instr Loc)) (fields : List String) : Option (List Bool) :=
  match seqRun [] [tref "P"] body with
  | .error _ => none
  | .ok (typed, store) =>
    let leading := (typed.take 2).filterMap fun t => t.info.cells[0]?
    match typed.getLast? with
    | some (.mk (.struct _ fs) _ _) => some <| fields.zipIdx.map fun (f, k) =>
        match fs.find? (·.1.desc == f), leading[k]? with
        | some (_, some (.mk .hole a _)), some c =>
          match a.cells[0]? with
          | some h => store.find h == store.find c
          | none => false
        | _, _ => false
    | _ => none

-- `values`: two holes of one type with distinct values, written in reverse.
#guard holeCells [int "10", int "20", lit (some "P") [fv "b" (hh 30), fv "a" (hh 31)]] ["a", "b"] == some [true, true]
#guard holeCells [int "10", int "20", lit (some "P") [fv "a" (hh 32), fv "b" (hh 33)]] ["a", "b"] == some [true, true]

/-! `both_reversed`: the enclosing fields (`k`, `j`) and the nested ones (`q`, `p`) are both
written in reverse, after a statement hole. In declared order the values are `_` 5, `j` 3,
`k` 4, `p` 1, `q` 2.5. `k` and `p` share a type, so a wrong grouping (permuting the outer
fields' cells across the nested run, or the nested ones across the outer) still type-checks:
`bothCells` checks the cell each hole is bound to. -/

def bothBody (vals : List (Instr Loc)) : List (Instr Loc) :=
  vals ++ [e (.binOp ⟨.add, l⟩ (hh 100) (e (.structGet (lit (some "Out3")
    [fv "k" (hh 101), fv "j" (hh 102), fv "i" (lit (some "In") [fv "q" (hh 103), fv "p" (hh 104)])]) (id "k"))))]
def bothVals : List (Instr Loc) := [int "5", as64 (int "3"), int "4", int "1", cast (flt "2.5") .f32]

#guard compileSeq [] [.i32] (bothBody bothVals) ==
  "i32.const 5; i64.const 3; i32.const 4; i32.const 1; f32.const 2.5; struct.new $In; struct.new $Out3; " ++
  "struct.get $Out3 $k; i32.add"
-- `both_reversed_mismatch` (`rejects.txt`): `j` (i64) and `k` (i32) swapped on the stack.
#guard rejectsSeq [] [.i32] (bothBody [int "5", int "4", as64 (int "3"), int "1", cast (flt "2.5") .f32])
  "type mismatch"

/-- The holes of a typed tree with the cells they were bound to. -/
partial def typedHoles : TypedInstr → List (Loc × Cell)
  | .mk .hole a _ => (a.cells[0]?.map fun c => [(a.loc, c)]).getD []
  | .mk (.binOp _ x y) _ _ => typedHoles x ++ typedHoles y
  | .mk (.structGet x _) _ _ => typedHoles x
  | .mk (.struct _ fs) _ _ => fs.flatMap fun (_, v) => match v with
    | some v => typedHoles v
    | none => []
  | _ => []

/-- For `both_reversed`: whether each hole (by its location, in the order `_`, `j`, `k`, `p`,
`q`) is bound to the cell of the corresponding leading statement. -/
def bothCells : Option (List Bool) :=
  match seqRun [] [.i32] (bothBody bothVals) with
  | .error _ => none
  | .ok (typed, store) =>
    let leading := (typed.take 5).filterMap fun t => t.info.cells[0]?
    let hs := match typed.getLast? with
      | some t => typedHoles t
      | none => []
    some <| [100, 102, 101, 104, 103].zipIdx.map fun (n, k) =>
      match hs.lookup ⟨1000 + n, 1001 + n⟩, leading[k]? with
      | some h, some c => store.find h == store.find c
      | _, _ => false

#guard bothCells == some [true, true, true, true, true]

-- Rejected, as the reference rejects them (`rejects.txt`).
-- `value_before`, the pinned upstream `holes.t/bad3`: `x: 1` is emitted before `y`'s hole.
#guard rejectsSeq [] [tref "P"] [int "1", lit (some "P") [fv "b" (hh 35), fv "a" (int "1")]] beforeHoleMsg
-- `field_expr_before`: the hole inside a field expression.
#guard rejectsSeq [] [tref "P"] [int "1", lit (some "P") [fv "b" (e (.binOp ⟨.add, l⟩ (hh 37) (int "1"))), fv "a" (int "3")]]
  beforeHoleMsg
-- `pun_before`, `pun_before_written_first`: a pun declared before the hole.
#guard rejectsSeq [("a", .i32)] [tref "P"] [int "1", lit (some "P") [fv "b" (hh 39), pn "a"]] beforeHoleMsg
#guard rejectsSeq [("a", .i32)] [tref "P"] [int "1", lit (some "P") [pn "a", fv "b" (hh 40)]] beforeHoleMsg
-- `nested_before`: an inner literal (emitted) declared before the outer hole.
#guard rejectsSeq [] [tref "Out2"] [int "1", as64 (int "3"),
    lit (some "Out2") [fv "j" (hh 42), fv "i" (lit (some "In") [fv "p" (hh 43), fv "q" (cast (flt "1.0") .f32)])]]
  beforeHoleMsg

-- Malformed literals keep their own errors: nothing is reordered or checked first.
#guard rejectsSeq [] [tref "P"] [int "1", int "2", lit (some "P") [fv "b" (hh 44), fv "b" (hh 45)]] "missing field `a`"
#guard rejectsSeq [] [tref "P"] [int "1", lit (some "P") [fv "b" (hh 46)]] "missing field `a`"
#guard rejectsSeq [] [tref "P"] [int "1", int "2", int "3", lit (some "P") [fv "b" (hh 47), fv "a" (hh 48), fv "z" (hh 49)]]
  "the struct provides 3 fields, its type has 2"

-- `emitted_first`: the reference accepts this, since `y` (the hole) is declared first. It was
-- rejected while `seqWith`'s statement-wide check ran on source order; it runs on the order
-- witness now (#8400), which leaves the order inside a literal to the literal.
#guard compileSeq [] [tref "Y"] [int "1", lit (some "Y") [fv "x" (int "2"), fv "y" (hh 51)]] ==
  "i32.const 1; i32.const 2; struct.new $Y"

/-! ### Descriptor allocations (`holes_desc.wax`)

The descriptor is elaborated first and takes its own holes; only the fields' holes are
reordered, and the descriptor's hole keeps the last value (it is emitted last). -/

def holeDescRecs : List RecType := [
  grp [("o", sub (.struct [fld "x" false (.value .i32), fld "y" false (.value .f64)]) (desc := some "od")),
       ("od", sub (.struct []) (descr := some "o"))],
  grp [("o2", sub (.struct [fld "x" false (.value .i32), fld "y" false (.value .i32)]) (desc := some "od2")),
       ("od2", sub (.struct []) (descr := some "o2"))]]
def GHD : GCEnv := { types := TypeTable.ofRecTypes holeDescRecs, customDescriptors := true }
def sd (d : Instr Loc) (fs : List (Ident × Option (Instr Loc))) : Instr Loc := e (.structDesc d fs)

-- `fields`: the fields reordered, the descriptor a value.
#guard compileSeq [("d", xref "od")] [tref "o"] [int "1", flt "2.5", sd (get "d") [fv "y" (hh 53), fv "x" (hh 54)]]
    (G := GHD) == "i32.const 1; f64.const 2.5; local.get $d; struct.new_desc $o"
-- `desc_hole`: the descriptor's hole takes the last value, the fields the two before it.
#guard compileSeq [("d", xref "od")] [tref "o"] [int "1", flt "2.5", get "d", sd (hh 56) [fv "y" (hh 57), fv "x" (hh 58)]]
    (G := GHD) == "i32.const 1; f64.const 2.5; local.get $d; struct.new_desc $o"
-- `desc_mismatch`, `desc_value_before`, `desc_pun_before_hole`.
#guard rejectsSeq [("d", xref "od")] [tref "o"] [flt "2.5", int "1", sd (get "d") [fv "y" (hh 59), fv "x" (hh 60)]]
  "type mismatch" (G := GHD)
#guard rejectsSeq [("d", xref "od2")] [tref "o2"] [int "1", sd (get "d") [fv "y" (hh 61), fv "x" (int "3")]]
  beforeHoleMsg (G := GHD)
#guard rejectsSeq [("d", xref "od2"), ("x", .i32), ("y", .i32)] [tref "o2"] [get "d", sd (hh 62) [pn "x", pn "y"]]
  beforeHoleMsg (G := GHD)


/-! ### Descriptor holes with no field hole left bound (`descriptor.txt`)

`descOperand` elaborates the descriptor first, so its holes are consumed before
`structHoles` runs: the statement may have no bound hole left. The fast path then still
checks a literal whose descriptor has a hole (it is emitted last, after the fields). -/

def holeDesc3Recs : List RecType := [
  grp [("o3", sub (.struct [fld "x" false (.value .i32), fld "y" false (.value .f64)]) (desc := some "od3")),
       ("od3", sub (.struct [fld "k" false (.value .i32)]) (descr := some "o3"))],
  grp [("e0", sub (.struct []) (desc := some "ed0")), ("ed0", sub (.struct []) (descr := some "e0"))],
  def1 "W3" (.struct [fld "a" false (.value .i32), fld "b" false (.value (tref "o3"))])]
def GHD3 : GCEnv := { types := TypeTable.ofRecTypes holeDesc3Recs, customDescriptors := true }

-- `desc_hole_no_fields`: only the descriptor is a hole.
#guard compileSeq [("d", xref "ed0")] [tref "e0"] [get "d", sd (hh 200) []] (G := GHD3) ==
  "local.get $d; struct.new_desc $e0"
-- `desc_hole_values_before`, `desc_hole_puns_before`: a field value or pun is emitted before the
-- descriptor's hole; no field hole is bound when the fields are checked.
#guard rejectsSeq [("d", xref "od3")] [tref "o3"] [get "d", sd (hh 201) [fv "y" (flt "2.0"), fv "x" (int "1")]]
  beforeHoleMsg (G := GHD3)
#guard rejectsSeq [("d", xref "od3"), ("x", .i32), ("y", .f64)] [tref "o3"] [get "d", sd (hh 202) [pn "y", pn "x"]]
  beforeHoleMsg (G := GHD3)
-- `desc_literal_hole_field_holes`: a literal as the descriptor; its hole takes the last value.
#guard compileSeq [] [tref "o3"] [int "1", flt "2.0", int "7",
    sd (lit (some "od3") [fv "k" (hh 203)]) [fv "y" (hh 204), fv "x" (hh 205)]] (G := GHD3) ==
  "i32.const 1; f64.const 2.0; i32.const 7; struct.new $od3; struct.new_desc $o3"
#guard rejectsSeq [] [tref "o3"] [int "7", sd (lit (some "od3") [fv "k" (hh 206)]) [fv "y" (flt "2.0"), fv "x" (int "1")]]
  beforeHoleMsg (G := GHD3)
-- `nested_desc_hole_descriptor` and its pun variant: a descriptor allocation as a field.
#guard compileSeq [("d", xref "od3")] [tref "W3"] [int "5", int "1", flt "2.0", get "d",
    lit (some "W3") [fv "a" (hh 207), fv "b" (sd (hh 208) [fv "y" (hh 209), fv "x" (hh 210)])]] (G := GHD3) ==
  "i32.const 5; i32.const 1; f64.const 2.0; local.get $d; struct.new_desc $o3; struct.new $W3"
#guard rejectsSeq [("d", xref "od3"), ("x", .i32)] [tref "W3"] [int "5", flt "2.0", get "d",
    lit (some "W3") [fv "a" (hh 211), fv "b" (sd (hh 212) [fv "y" (hh 213), pn "x"])]] beforeHoleMsg (G := GHD3)

/-! ## The order witness for the shared `before_hole` (#8400), exhaustively

The shared `seqWith` check (`beforeHole`) runs on `witnessEvents` (a struct literal's holes
grouped before its emissions), and each literal checks its own level in declared order
(`structHoles`, `declaredEvents`). Below, over every statement of a bounded family, that
combination is compared with the true rule, emission before a hole in the **declared**
emission order of every literal (upstream's): they agree on all of them. This is bounded
evidence about verdicts, not a general proof, and not about diagnostic positions.
The former combination (`holeEvents` globally, `sourceOrder`) rejected a superset: the false
rejections #8400 removed. `beforeHole` is checked to be the witness check on every statement.

The family: an outer literal `{T| …}` of two fields, declared in either order and written in
either order; each field a hole, a value, a pun, or a nested literal `{U| …}` (declared in
either order, written in either order) whose fields are each a hole, a value or a pun; the
literal alone, after an emitted value (`1 + lit`), or before a hole (`lit + _`). -/

def mT (n : String) (fs : List String) : RecType := def1 n (.struct (fs.map fun f => fld f false (.value .i32)))
def mTypes : TypeTable := TypeTable.ofRecTypes
  [mT "T12" ["f1", "f2"], mT "T21" ["f2", "f1"], mT "U12" ["g1", "g2"], mT "U21" ["g2", "g1"]]

/-- The true emission events: `holeEvents` with every literal in declared order and a pun
emitted. -/
partial def trueEvents (dd : String := "T12") (i : Instr Loc) : List (Bool × Loc) :=
  let fieldsIn (decl : List (Ident × FieldType)) (fs : List (Ident × Option (Instr Loc))) :=
    decl.flatMap (fun (f, _) => match fieldFor fs f with
      | some (_, some v) => trueEvents dd v
      | some (p, none) => [(false, p.loc)]
      | none => [])
  match i.desc with
  | .hole => [(true, i.info)]
  | .struct (some n) fs => fieldsIn ((mTypes.structFields? n.desc).getD []) fs ++ [(false, i.info)]
  -- A descriptor allocation of the type `dd` describes: the fields, then the descriptor.
  | .structDesc d fs => fieldsIn ((mTypes.structFields? dd).getD []) fs ++ trueEvents dd d ++ [(false, i.info)]
  | d => holeEvents.prefix d ++ (holeEvents.children d).flatMap (trueEvents dd) ++ [(false, i.info)]

/-- The struct literals of a statement, at every depth. -/
partial def literals (i : Instr Loc) : List (Instr Loc) :=
  (if isStructLit i.desc then [i] else []) ++ (holeEvents.children i.desc).flatMap literals

def violates (ev : List (Bool × Loc)) : Bool :=
  match ev.findIdx? (!·.1) with
  | some k => (ev.drop k).any (·.1)
  | none => false

/-- What every literal checks at its own level when it is elaborated (`structHoles`). -/
def levelChecks (i : Instr Loc) (dd : String := "T12") : Bool :=
  (literals i).any fun lit => match lit.desc with
    | .struct (some n) fs =>
      let decl := (mTypes.structFields? n.desc).getD []
      exactFields decl fs && violates (declaredEvents decl fs none)
    | .structDesc d fs =>
      let decl := (mTypes.structFields? dd).getD []
      exactFields decl fs && violates (declaredEvents decl fs (some d))
    | _ => false

def proposed (i : Instr Loc) (dd : String := "T12") : Bool := violates (witnessEvents i) || levelChecks i dd
def sourceOrder (i : Instr Loc) (dd : String := "T12") : Bool := violates (holeEvents i) || levelChecks i dd
def truth (i : Instr Loc) (dd : String := "T12") : Bool := violates (trueEvents dd i)

def mLit (t : String) (fs : List (Ident × Option (Instr Loc))) : Instr Loc := e (.struct (some (id t)) fs)
def leafChoices (f : String) : List (Ident × Option (Instr Loc)) :=
  [(id f, some (hh 0)), (id f, some (int "1")), (id f, none)]
def nestedChoices (f : String) : List (Ident × Option (Instr Loc)) :=
  ["U12", "U21"].flatMap fun u => (leafChoices "g1").flatMap fun a => (leafChoices "g2").flatMap fun b =>
    [(id f, some (mLit u [a, b])), (id f, some (mLit u [b, a]))]
def fieldChoices (f : String) : List (Ident × Option (Instr Loc)) := leafChoices f ++ nestedChoices f
def family : List (Instr Loc) :=
  ["T12", "T21"].flatMap fun t => (fieldChoices "f1").flatMap fun a => (fieldChoices "f2").flatMap fun b =>
    [mLit t [a, b], mLit t [b, a]].flatMap fun lit =>
      [lit, e (.binOp ⟨.add, l⟩ (int "1") lit), e (.binOp ⟨.add, l⟩ lit (hh 9))]

#guard family.length == 2 * 39 * 39 * 2 * 3
-- The proposal decides exactly the true rule on every statement of the family.
#guard family.all fun i => proposed i == truth i
-- The former source-order rule never accepts a violation, and rejects some valid statements.
#guard family.all fun i => !truth i || sourceOrder i
#guard (family.filter fun i => sourceOrder i && !truth i).length > 0
#guard (family.filter truth).length == 14672 && (family.filter fun i => sourceOrder i && !truth i).length == 546
-- The production check (`beforeHole`, run by `seqWith`) is the witness check.
#guard family.all fun i => (beforeHole i).isSome == violates (witnessEvents i)

/-- A level check whose nested literals use their source order (`holeEvents`), as `structHoles`
did before: it reintroduces false rejections inside nested literals, so the per-level check
must use the witness for subtrees. -/
def levelChecksSource (i : Instr Loc) : Bool :=
  (literals i).any fun lit => match lit.desc with
    | .struct (some n) fs =>
      let decl := (mTypes.structFields? n.desc).getD []
      let ev := decl.flatMap (fun (f, _) => match fieldFor fs f with
        | some (_, some v) => holeEvents v
        | some (p, none) => [(false, p.loc)]
        | none => [])
      exactFields decl fs && violates ev
    | _ => false
#guard (family.filter fun i => (violates (witnessEvents i) || levelChecksSource i) != truth i).length == 152
-- The witness alone drops only violations inside a literal (each found by a level check),
-- never one with an event outside: with the level checks off, a statement whose literals'
-- own levels are all fine is rejected by the witness exactly when it is truly rejected.
#guard family.all fun i => levelChecks i || violates (witnessEvents i) == truth i

/-! ### Descriptor allocations

The same comparison for `{descriptor(d) | f1: …, f2: …}`. The descriptor is typed first but
emitted last, after the fields; `witnessEvents` groups its holes with the fields' (it is an
operand of the literal), and the level check includes it last (`declaredEvents … (some d)`).
The family: the described type declared `(f1, f2)` or `(f2, f1)`, fields written in either
order, each a hole, a value, a pun, or a nested ordinary literal; the descriptor a hole, a
value, or a nested literal (as a descriptor-typed allocation would be); alone, after an
emitted value, or before a hole. -/

def descFieldChoices (f : String) : List (Ident × Option (Instr Loc)) :=
  leafChoices f ++ [(id f, some (mLit "U12" [(id "g2", some (hh 0)), (id "g1", some (hh 0))])),
    (id f, some (mLit "U12" [(id "g2", some (int "1")), (id "g1", some (hh 0))]))]
def descChoices : List (Instr Loc) :=
  [hh 0, int "1"] ++ ["U12", "U21"].flatMap fun u => (leafChoices "g1").flatMap fun a =>
    (leafChoices "g2").flatMap fun b => [mLit u [a, b], mLit u [b, a]]
def descFamily : List (Instr Loc) :=
  descChoices.flatMap fun d => (descFieldChoices "f1").flatMap fun a => (descFieldChoices "f2").flatMap fun b =>
    [e (.structDesc d [a, b]), e (.structDesc d [b, a])].flatMap fun lit =>
      [lit, e (.binOp ⟨.add, l⟩ (int "1") lit), e (.binOp ⟨.add, l⟩ lit (hh 9))]

#guard descFamily.length == 38 * 5 * 5 * 2 * 3
#guard ["T12", "T21"].all fun dd => descFamily.all fun i => proposed i dd == truth i dd
#guard ["T12", "T21"].all fun dd => descFamily.all fun i => !truth i dd || sourceOrder i dd
#guard descFamily.all fun i => (beforeHole i).isSome == violates (witnessEvents i)
-- 5,700 statements per declared order: 5,096 truly rejected; the source-order check also rejected 157
-- valid ones.
#guard (["T12", "T21"].map fun dd => ((descFamily.filter (truth · dd)).length,
    (descFamily.filter fun i => sourceOrder i dd && !truth i dd).length)) == [(5096, 157), (5096, 157)]
-- A witness that left the descriptor out of the grouping (fields' holes, fields' emissions,
-- then the descriptor's events in place) would still be exact here: the descriptor is
-- emitted last, and the level check covers it either way. Grouping it is the simpler rule.
def witnessDescLast (i : Instr Loc) : List (Bool × Loc) :=
  match i.desc with
  | .structDesc d fs =>
    let ev := (fs.filterMap (·.2)).flatMap witnessEvents
    ev.filter (·.1) ++ ev.filter (!·.1) ++ witnessEvents d ++ [(false, i.info)]
  | _ => witnessEvents i
#guard ["T12", "T21"].all fun dd => descFamily.all fun i =>
  !(i.desc matches .structDesc ..) || (violates (witnessDescLast i) || levelChecks i dd) == truth i dd


/-! ## The `before_hole` position (#8400)

`seqWith` still rejects exactly when `beforeHole` does, with the same message, before the
literal is elaborated. It reports the first value emitted before a hole in declared order
when every literal of the statement resolves by syntax (`declaredOrderEvents`), reading the
types from the module environment, as production does (`GCEnv.ofModuleEnv`). Values sit at
distinct locations (`at n`). `P` declares `a` then `b`. -/
section Positions

def locAt (n : Nat) : Loc := ⟨3000 + n, 3001 + n⟩
def intAt (n : Nat) (s : String) : Instr Loc := .mk (.int s) (locAt n) {}
def fltAt (n : Nat) (s : String) : Instr Loc := .mk (.float s) (locAt n) {}
def pnAt (n : Nat) (x : String) : Ident × Option (Instr Loc) := (⟨x, locAt n⟩, none)
/-- `1; s.f + _`. -/
def readThenHole (s : Instr Loc) (f : String) (k : Nat) : List (Instr Loc) :=
  [int "1", e (.binOp ⟨.add, l⟩ (e (.structGet s (id f))) (hh k))]

/-- Recursion groups as a module environment. -/
def moduleOf (recs : List RecType) : ModuleEnv :=
  { types := recs.flatten.map fun m => (m.desc.1.desc, m.desc.2)
    recGroups := recs.map (·.map (·.desc.1.desc)) }
def holeModule : ModuleEnv := moduleOf holeRecs

/-- Elaborate a function body in module environment `env`; the diagnostic, if any. -/
def diagIn (env : ModuleEnv) (params : List (String × ValType)) (body : List (Instr Loc))
    (customDescriptors := false) : Option Diag :=
  match Elab.run env (elabFuncWith (cfgFor (GCEnv.ofModuleEnv env customDescriptors))
      (params.map fun (n, t) => (some (id n), t)) [.i32] body l) with
  | .error d => some d
  | .ok _ => none

/-- Rejected with `msg` at value `n`. -/
def rejectsAt (n : Nat) (d : Option Diag) (msg := beforeHoleMsg) : Bool :=
  d.any fun d => d.loc == locAt n && d.message == msg

-- `written_name`: `{P| b: 2, a: 1}`: `a`'s value is emitted first.
#guard rejectsAt 2 (diagIn holeModule [] (readThenHole (lit (some "P") [fv "b" (intAt 1 "2"), fv "a" (intAt 2 "1")]) "a" 60))
-- The hole inside the literal instead (`{P| b: _, a: 1}`): `structHoles` reports `a`'s value
-- (declared first, emitted before `b`'s hole) during elaboration, at the same value the
-- outside hole now reports.
#guard rejectsAt 2 (diagIn holeModule [] [int "1", lit (some "P") [fv "b" (hh 59), fv "a" (intAt 2 "1")]])
-- The same statement without the types in the environment: the witness's (source-first) value.
#guard rejectsAt 1 (diagIn {} [] (readThenHole (lit (some "P") [fv "b" (intAt 1 "2"), fv "a" (intAt 2 "1")]) "a" 61))
-- `inferred_from_fields`: `{b, a}` is only `P`.
#guard rejectsAt 2 (diagIn holeModule [] (readThenHole (lit none [fv "b" (intAt 1 "2"), fv "a" (intAt 2 "1")]) "a" 62))
-- `puns`: a pun is an emitted value.
#guard rejectsAt 2 (diagIn holeModule [("a", .i32), ("b", .i32)] (readThenHole (lit (some "P") [pnAt 1 "b", pnAt 2 "a"]) "a" 63))
-- `nested_inner_reversed`: `Out2` declares `i: &In` first, `In` declares `p` first.
#guard rejectsAt 2 (diagIn holeModule [] (readThenHole (lit (some "Out2")
    [fv "i" (lit (some "In") [fv "q" (fltAt 1 "1.0"), fv "p" (intAt 2 "1")]), fv "j" (intAt 3 "3")]) "j" 64))

-- Fallback: an ambiguous field set (`{y, x}` is `S` or `Y`) keeps the witness's position.
#guard rejectsAt 1 (diagIn holeModule [] (readThenHole (lit none [fv "y" (intAt 1 "2"), fv "x" (intAt 2 "1")]) "x" 65))
-- Unchanged precedence and position where elaboration would reject the literal: `before_hole`
-- is still reported first, at the witness's value (missing, extra, duplicate field; unbound).
#guard rejectsAt 1 (diagIn holeModule [] (readThenHole (lit (some "P") [fv "b" (intAt 1 "2")]) "b" 66))
#guard rejectsAt 1 (diagIn holeModule [] (readThenHole (lit (some "P")
    [fv "b" (intAt 1 "2"), fv "a" (intAt 2 "1"), fv "z" (intAt 3 "3")]) "a" 67))
#guard rejectsAt 1 (diagIn holeModule [] (readThenHole (lit (some "P") [fv "b" (intAt 1 "2"), fv "b" (intAt 2 "1")]) "b" 68))
#guard rejectsAt 1 (diagIn holeModule [] (readThenHole (lit (some "Z") [fv "b" (intAt 1 "2"), fv "a" (intAt 2 "1")]) "a" 69))
-- A type with a descriptor clause, allocated without one (`o2` declares `x` first).
#guard rejectsAt 1 (diagIn (moduleOf holeDescRecs) [] (readThenHole (lit (some "o2") [fv "y" (intAt 1 "2"), fv "x" (intAt 2 "1")]) "x" 71))
-- A descriptor allocation whose descriptor is a local settled at an exact reference
-- (`localDescTarget?`): its fields in the described type's order (`o2` declares `x` first).
#guard rejectsAt 2 (diagIn (moduleOf holeDescRecs) [("d", xref "od2")]
    (readThenHole (sd (get "d") [fv "y" (intAt 1 "2"), fv "x" (intAt 2 "1")]) "x" 72)
    (customDescriptors := true))
/-- `stmts; {descriptor(dn)| y: 2, x: 1}.x + _` with parameters `ps`, with the descriptor
aliases `ODE = &!od2`, `ODC = ODE`, `ODN = &od2` and a global `gd : &!od2`. -/
def letIn (pats : List (Option Ident × Option ValType)) (v : Instr Loc) : Instr Loc :=
  e (.let_ pats (some v))
def descModule : ModuleEnv :=
  { moduleOf holeDescRecs with
    aliases := [("ODE", xref "od2"), ("ODC", .alias (id "ODE")), ("ODN", .ref ⟨false, .type_ (id "od2")⟩)]
    globals := [("gd", false, xref "od2")] }
def descDiag (ps : List (String × ValType)) (stmts : List (Instr Loc)) (dn : Instr Loc) (k : Nat) :
    Option Diag :=
  diagIn descModule ps (stmts ++ readThenHole (sd dn [fv "y" (intAt 1 "2"), fv "x" (intAt 2 "1")]) "x" k)
    (customDescriptors := true)
-- Resolved: an exact alias and an alias chain, a copy `let e = d`, an annotated `let e: ODE`,
-- and `let e: &!od2 = d` shadowing a parameter `e: i32`.
#guard rejectsAt 2 (descDiag [("d", .alias (id "ODE"))] [] (get "d") 111)
#guard rejectsAt 2 (descDiag [("d", .alias (id "ODC"))] [] (get "d") 112)
#guard rejectsAt 2 (descDiag [("d", xref "od2")] [letIn [(some (id "e"), none)] (get "d")] (get "e") 113)
#guard rejectsAt 2 (descDiag [("d", xref "od2")] [letIn [(some (id "e"), some (.alias (id "ODE")))] (get "d")] (get "e") 114)
#guard rejectsAt 2 (descDiag [("d", xref "od2"), ("e", .i32)] [letIn [(some (id "e"), some (xref "od2"))] (get "d")] (get "e") 115)
-- Fallback, the witness's value: a non-exact parameter, a non-exact alias, an inner non-exact
-- `let d: &od2 = d` shadowing an exact parameter, a local not yet initialized, a global, and
-- an operand that is not a bare local read.
#guard rejectsAt 1 (descDiag [("d", .ref ⟨false, .type_ (id "od2")⟩)] [] (get "d") 116)
#guard rejectsAt 1 (descDiag [("d", .alias (id "ODN"))] [] (get "d") 117)
#guard rejectsAt 1 (descDiag [("d", xref "od2")] [letIn [(some (id "d"), some (.ref ⟨false, .type_ (id "od2")⟩))] (get "d")] (get "d") 118)
#guard rejectsAt 1 (descDiag [] [e (.let_ [(some (id "u"), some (xref "od2"))] none)] (get "u") 119)
#guard rejectsAt 1 (descDiag [] [] (get "gd") 120)
#guard rejectsAt 1 (descDiag [("d", xref "od2")] [] (e (.sequence [get "d"])) 121)
-- The model consults the resolver only for a bare read: even a resolver answering for every
-- operand leaves a compound descriptor operand unresolved.
#guard (declaredOrderEventsWith (fun _ => some (id "o2")) (moduleOf holeDescRecs).typeTable
  (resolvedValType? (moduleOf holeDescRecs)) none
  (sd (e (.sequence [get "d"])) [fv "y" (intAt 1 "2"), fv "x" (intAt 2 "1")])) == none
#guard ((declaredOrderEventsWith (fun _ => some (id "o2")) (moduleOf holeDescRecs).typeTable
  (resolvedValType? (moduleOf holeDescRecs)) none
  (sd (get "d") [fv "y" (intAt 1 "2"), fv "x" (intAt 2 "1")])).map (·.map (·.2))) ==
  some [locAt 2, locAt 1, l, l]
-- The stateless model still resolves no descriptor allocation.
#guard declaredOrderEvents (moduleOf holeDescRecs).typeTable (resolvedValType? (moduleOf holeDescRecs)) none
  (sd (get "d") [fv "y" (intAt 1 "2"), fv "x" (intAt 2 "1")]) == none
-- A field value of the wrong type: `before_hole` is still reported first, now at the value
-- declared first.
#guard rejectsAt 2 (diagIn holeModule [] (readThenHole (lit (some "P") [fv "b" (fltAt 1 "2.0"), fv "a" (intAt 2 "1")]) "a" 70))

-- A written array gives its elements (and `[A| v; n]` its initial value) its element type as
-- the expected type (`arrayOperandExpected`). `{x, y}` is `S` or `Y` (`Y` declares `y` first),
-- so only the element type resolves it.
def arrRecs : List RecType := holeRecs ++ [
  def1 "AY" (.array ⟨false, .value (tref "Y")⟩), def1 "AYN" (.array ⟨false, .value (tref "Y" true)⟩),
  def1 "AI" (.array ⟨false, .value .i32⟩), def1 "AB" (.array ⟨false, .packed .i8⟩),
  def1 "AR" (.array ⟨false, .value (.alias (id "RY"))⟩),
  def1 "ARN" (.array ⟨false, .value (.alias (id "RYN"))⟩),
  def1 "ARC" (.array ⟨false, .value (.alias (id "R1"))⟩),
  def1 "ARX" (.array ⟨false, .value (.alias (id "C1"))⟩),
  def1 "ARU" (.array ⟨false, .value (.alias (id "Nope"))⟩),
  def1 "ARS" (.array ⟨false, .value (.alias (id "W"))⟩)]
/-- Aliases: `RY = &Y`, `RYN = &?Y`, a chain `R1 = R2 = &Y`, a cycle `C1 = C2 = C1`, a scalar
`W = i32`. -/
def arrModule : ModuleEnv :=
  { moduleOf arrRecs with
    aliases := [("RY", tref "Y"), ("RYN", tref "Y" true), ("R1", .alias (id "R2")),
      ("R2", tref "Y"), ("C1", .alias (id "C2")), ("C2", .alias (id "C1")), ("W", .i32)] }
def xyAt (n m : Nat) : Instr Loc := lit none [fv "x" (intAt n "1"), fv "y" (intAt m "2")]
def arrFixed (t : Option String) (es : List (Instr Loc)) : Instr Loc := e (.arrayFixed (t.map id) es)
#guard rejectsAt 2 (diagIn arrModule [] [int "1", arrFixed (some "AY") [xyAt 1 2, hh 73]])
#guard rejectsAt 2 (diagIn arrModule [] [int "1", arrFixed (some "AYN") [xyAt 1 2, hh 74]])
#guard rejectsAt 2 (diagIn arrModule [] [int "1", e (.array (some (id "AY")) (xyAt 1 2) (hh 75))])
-- Before this rule, and without the types: the witness's (source-first) value.
#guard rejectsAt 1 (diagIn {} [] [int "1", arrFixed (some "AY") [xyAt 1 2, hh 76]])
-- The written element name still wins (`S` declares `x` first).
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "AY") [lit (some "S") [fv "x" (intAt 1 "1"), fv "y" (intAt 2 "2")], hh 77]])
-- No element type: an unwritten array, a struct name, an unbound name, scalar elements.
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed none [xyAt 1 2, hh 78]])
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "S") [xyAt 1 2, hh 79]])
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "Z") [xyAt 1 2, hh 80]])
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "AI") [xyAt 1 2, hh 81]])
-- A packed element type: no expected type.
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "AB") [xyAt 1 2, hh 84]])
-- An element type written through aliases is expanded as `resolveValType` expands it: direct,
-- nullable, a chain.
#guard rejectsAt 2 (diagIn arrModule [] [int "1", arrFixed (some "AR") [xyAt 1 2, hh 85]])
#guard rejectsAt 2 (diagIn arrModule [] [int "1", arrFixed (some "ARN") [xyAt 1 2, hh 86]])
#guard rejectsAt 2 (diagIn arrModule [] [int "1", arrFixed (some "ARC") [xyAt 1 2, hh 87]])
-- Where it fails (a cycle, an unbound alias) or reaches a scalar: no expected type.
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "ARX") [xyAt 1 2, hh 88]])
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "ARU") [xyAt 1 2, hh 89]])
#guard rejectsAt 1 (diagIn arrModule [] [int "1", arrFixed (some "ARS") [xyAt 1 2, hh 90]])
-- A struct field's type is expanded the same way: `{SF_| k: 3, f: {x: 1, y: 2}}.k + _`, each
-- `SF_` declaring `f` (of an alias type) before `k`, so the first value emitted is `f`'s
-- declared-first field, `y` (at 2) when `f`'s type resolves to `&Y`; else the witness's `k`
-- (at 3).
def sfRecs (n a : String) : RecType :=
  def1 n (.struct [fld "f" false (.value (.alias (id a))), fld "k" false (.value .i32)])
def sfModule : ModuleEnv :=
  { arrModule with
    types := arrModule.types ++ (["RY", "RYN", "R1", "C1", "Nope", "W"].map fun a =>
      ("SF" ++ a, ((sfRecs ("SF" ++ a) a).head!.desc.2)))
    recGroups := arrModule.recGroups ++ ["RY", "RYN", "R1", "C1", "Nope", "W"].map fun a => ["SF" ++ a] }
def sfStmt (t : String) (inner : Instr Loc) (k : Nat) : List (Instr Loc) :=
  readThenHole (lit (some t) [fv "k" (intAt 3 "3"), fv "f" inner]) "k" k
#guard rejectsAt 2 (diagIn sfModule [] (sfStmt "SFRY" (xyAt 1 2) 91))
#guard rejectsAt 2 (diagIn sfModule [] (sfStmt "SFRYN" (xyAt 1 2) 92))
#guard rejectsAt 2 (diagIn sfModule [] (sfStmt "SFR1" (xyAt 1 2) 93))
#guard rejectsAt 3 (diagIn sfModule [] (sfStmt "SFC1" (xyAt 1 2) 94))
#guard rejectsAt 3 (diagIn sfModule [] (sfStmt "SFNope" (xyAt 1 2) 95))
#guard rejectsAt 3 (diagIn sfModule [] (sfStmt "SFW" (xyAt 1 2) 96))
-- An exact reference alias (`RYE = &!Y`), with custom descriptors as the type requires: the
-- `before_hole` diagnostic, at `y`'s value. Without the alias table, the witness's `k`.
def sfExactModule : ModuleEnv :=
  { sfModule with
    aliases := sfModule.aliases ++ [("RYE", .ref ⟨false, .exact (id "Y")⟩)]
    types := sfModule.types ++ [("SFRYE", (sfRecs "SFRYE" "RYE").head!.desc.2)]
    recGroups := sfModule.recGroups ++ [["SFRYE"]] }
#guard rejectsAt 2 (diagIn sfExactModule [] (sfStmt "SFRYE" (xyAt 1 2) 98) (customDescriptors := true))
#guard rejectsAt 3 (diagIn { sfExactModule with aliases := [] } [] (sfStmt "SFRYE" (xyAt 1 2) 99)
  (customDescriptors := true))
-- A written inner name still wins (`S` declares `x` first).
#guard rejectsAt 1 (diagIn sfModule [] (sfStmt "SFRY"
    (lit (some "S") [fv "x" (intAt 1 "1"), fv "y" (intAt 2 "2")]) 97))
-- `resolvedValType?` is `resolveValType`'s result, or `none` where it fails.
#guard resolvedValType? arrModule (.alias (id "R1")) == some (tref "Y")
#guard resolvedValType? arrModule (.alias (id "C1")) == none
#guard resolvedValType? arrModule (.alias (id "Nope")) == none
#guard resolvedValType? arrModule .i32 == some .i32
-- An unwritten array takes its type from the struct field it fills, as `resolveName` does:
-- `{SA| k: 3, f: [{x: 1, y: 2}]}.k + _` with `SA = {f: &AY, k: i32}` (`f` declared first).
def saModule : ModuleEnv :=
  { arrModule with
    types := arrModule.types ++ [("SA", (def1 "SA" (.struct [fld "f" false (.value (tref "AY")),
      fld "k" false (.value .i32)])).head!.desc.2)]
    recGroups := arrModule.recGroups ++ [["SA"]] }
#guard rejectsAt 2 (diagIn saModule [] (readThenHole
  (lit (some "SA") [fv "k" (intAt 3 "3"), fv "f" (arrFixed none [xyAt 1 2])]) "k" 100))
#guard rejectsAt 2 (diagIn saModule [] (readThenHole
  (lit (some "SA") [fv "k" (intAt 3 "3"), fv "f" (e (.array none (xyAt 1 2) (int "2")))]) "k" 101))
-- A hole inside the literal: `structHoles` rejects (on `declaredEvents`, unchanged) and
-- reports the first value emitted in declared order (`structHolesPos`): `{SA| k: _, f: [{x: 1,
-- y: 2}]}` at `y`'s value, as `Y` declares `y` first; a written inner `{Y| …}` likewise.
#guard rejectsAt 2 (diagIn saModule [] [int "1", lit (some "SA") [fv "k" (hh 108), fv "f" (arrFixed none [xyAt 1 2])]])
#guard rejectsAt 2 (diagIn saModule [] [int "1", lit (some "SA") [fv "k" (hh 109),
  fv "f" (arrFixed none [lit (some "Y") [fv "x" (intAt 1 "1"), fv "y" (intAt 2 "2")]])]])
-- A written inner `{S| …}` (`x` first) keeps the first value.
#guard rejectsAt 1 (diagIn saModule [] [int "1", lit (some "SA") [fv "k" (hh 110),
  fv "f" (arrFixed none [lit (some "S") [fv "x" (intAt 1 "1"), fv "y" (intAt 2 "2")]])]])
-- Without the field's type, the witness's `k`.
#guard rejectsAt 3 (diagIn { saModule with types := [], recGroups := [] } [] (readThenHole
  (lit (some "SA") [fv "k" (intAt 3 "3"), fv "f" (arrFixed none [xyAt 1 2])]) "k" 102))
-- A single annotated `let` checks its initializer against the annotation (`letAnnotation?`):
-- `let a: &AY = [{x: 1, y: 2}, _]`. Unannotated, or with several bindings: no expected type.
def letAt (pats : List (Option Ident × Option ValType)) (v : Instr Loc) : Instr Loc :=
  e (.let_ pats (some v))
#guard rejectsAt 2 (diagIn arrModule [] [int "1", letAt [(some (id "a"), some (tref "AY"))] (arrFixed none [xyAt 1 2, hh 103])])
#guard rejectsAt 2 (diagIn { arrModule with aliases := arrModule.aliases ++ [("RYA", tref "AY")] } []
  [int "1", letAt [(some (id "a"), some (.alias (id "RYA")))] (arrFixed none [xyAt 1 2, hh 104])])
#guard rejectsAt 1 (diagIn arrModule [] [int "1", letAt [(some (id "a"), none)] (arrFixed none [xyAt 1 2, hh 105])])
-- A struct literal as the initializer: the model reads it in the annotation's order (`Y`
-- declares `y` first) ...
#guard (declaredOrderEvents arrModule.typeTable (resolvedValType? arrModule) none
    (letAt [(some (id "a"), some (tref "Y"))] (xyAt 1 2))).map (·.map (·.2)) ==
  some [locAt 2, locAt 1, l, l]
-- ... but every hole of such a statement is inside the literal, so `structHoles` reports it
-- during elaboration, in the same declared order: `let a: &Y = {x: _, y: 2}` at `y`'s value.
#guard rejectsAt 2 (diagIn arrModule [] [int "1", letAt [(some (id "a"), some (tref "Y"))]
  (lit none [fv "x" (hh 107), fv "y" (intAt 2 "2")])])
#guard rejectsAt 1 (diagIn arrModule [] [int "1", letAt [(some (id "a"), some (tref "AY")), (some (id "b"), some .i32)]
  (e (.sequence [arrFixed none [xyAt 1 2, hh 106], int "3"]))])
-- The length operand takes no element type (`[AY| _; {x: 1, y: 2}.x + _]`).
#guard rejectsAt 1 (diagIn arrModule [] [int "1", e (.array (some (id "AY")) (hh 83) (e (.binOp ⟨.add, l⟩ (e (.structGet (xyAt 1 2) (id "x"))) (hh 82))))])

-- `construct?`'s resolution order, now through the shared `TypeTable.structName?`
-- (`A` and `B` have the same field set; `P` is the only `{a, b}`): written name, then unique
-- field set, then expected type; ambiguous and unexpected is an error.
#guard compileSeq [] [tref "A"] [lit (some "A") [fv "n" (as64 (int "2")), fv "m" (int "1")]] ==
  "i32.const 1; i64.const 2; struct.new $A"
#guard compileSeq [] [tref "B"] [lit (some "B") [fv "m" (int "1"), fv "n" (as64 (int "2"))]] ==
  "i64.const 2; i32.const 1; struct.new $B"
-- The written name wins over the expected type (`B` is not an `A`).
#guard rejectsSeq [] [tref "A"] [lit (some "B") [fv "m" (int "1"), fv "n" (as64 (int "2"))]] "type mismatch"
-- Ambiguous fields: the expected type decides; without one, the type must be written.
#guard compileSeq [] [tref "B"] [lit none [fv "m" (int "1"), fv "n" (as64 (int "2"))]] ==
  "i64.const 2; i32.const 1; struct.new $B"
#guard rejectsSeq [] [.i32] [let1 "s" none (lit none [fv "m" (int "1"), fv "n" (as64 (int "2"))]), int "0"]
  "cannot infer the struct type; write it"
-- A unique field set wins over the expected type: `{a, b}` is a `P`, not the expected `Q`
-- (which would report `missing field`).
#guard rejectsSeq [] [tref "Q"] [lit none [fv "a" (int "1"), fv "b" (int "2")]] "type mismatch"

end Positions

end

end Silmaril.Wasm.Wax.Full.Lower.GC.Tests
