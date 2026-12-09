module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

/-! # Module vertical slice: a whole Wax module to the text target

The module below, written as syntax, goes through `Lower.lowerModule`. It is compared,
field by field, with the reference compiler's WAT (`wax` v0.3.0, `-f wat`):

```
#![module = "demo"]
type word = i64;
import "env" { fn log(x: i32); }
const base: i32 = 40;
let counter = 0;
#[export]
fn add(x: i32, y: i32) -> i32 { x + y; }
#[export = "main"]
#[start]
fn run() { counter = add(base, 2); log(counter); }
fn wide(w: word) -> word { w * 2; }
```

```
(module $demo
  (@type $word i64)
  (import "env" "log" (func $log (param $x i32)))
  (global $base i32 (i32.const 40))
  (global $counter (mut i32) (i32.const 0))
  (func $add (export "add") (param $x i32) (param $y i32) (result i32)
    (i32.add (local.get $x) (local.get $y)))
  (func $run (export "main")
    (global.set $counter (call $add (global.get $base) (i32.const 2)))
    (call $log (global.get $counter)))
  (start $run)
  (func $wide (param $w (@type $word)) (result (@type $word))
    (i64.mul (local.get $w) (i64.const 2))))
```
-/

namespace Silmaril.Wasm.Wax.Full.Lower.ModuleTests

meta section

open Target Elab

def l : Loc := ⟨0, 0⟩

/-- A string literal at the AST's string type (`String` in contract v1, bytes in v2). -/
class OfStr (α : Type) where ofStr : String → α
instance : OfStr String := ⟨id⟩
instance : OfStr (List UInt8) := ⟨fun s => s.toUTF8.toList⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def flt (s : String) : Instr Loc := e (.float s)
def bin (op : BinOp) (a b : Instr Loc) : Instr Loc := e (.binOp ⟨op, l⟩ a b)
def setOp (x : String) (op : Option BinOp) (v : Instr Loc) : Instr Loc :=
  e (.set (id x) (op.map (⟨·, l⟩)) v)

def showIdx : TIdx → String | .id s => "$" ++ s | .num n => toString n
def showTy : TValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64" | _ => "?"
def showI : TInstr → String
  | .globalGet x => "global.get " ++ showIdx x
  | .globalSet x => "global.set " ++ showIdx x
  | .const (.i32 s) => "i32.const " ++ s | .const (.i64 s) => "i64.const " ++ s
  | .binOp (.i32 .add) => "i32.add" | .binOp (.i64 .mul) => "i64.mul"
  | .call f => "call " ++ showIdx f
  | .callRef t => "call_ref " ++ showIdx t
  | .refFunc f => "ref.func " ++ showIdx f
  | .localGet x => "local.get " ++ showIdx x
  | .localSet x => "local.set " ++ showIdx x
  | _ => "?"
def showIs (is : List TInstr) : String := " ".intercalate (is.map showI)

def fld (d : ModuleField Loc) : Located (ModuleField Loc) := ⟨d, l⟩
def attr (n : String) (v : Option (Instr Loc) := none) : Attribute :=
  { name := n, value := v, guard := none, span := l }
def str (s : String) : Instr Loc := .mk (.string none s.toUTF8.toList) l {}
def sig (ps : List (String × ValType)) (rs : List ValType) : FuncType :=
  ⟨ps.map fun (n, t) => ⟨(some (id n), t), l⟩, rs⟩

def demo : Module Loc := [
  fld (.moduleAnnotation [attr "module" (str "demo")]),
  fld (.typeAlias (id "word") .i64),
  fld (.importGroup ⟨OfStr.ofStr "env", l⟩ [⟨⟨id "log", .func none (some (sig [("x", .i32)] [])) false, []⟩, l⟩]),
  fld (.global (id "base") false (some .i32) (int "40") []),
  fld (.global (id "counter") true none (int "0") []),
  fld (.func (id "add") none (some (sig [("x", .i32), ("y", .i32)] [.i32]))
    (none, [bin .add (get "x") (get "y")]) [attr "export"]),
  fld (.func (id "run") none (some (sig [] []))
    (none, [setOp "counter" none (e (.call (get "add") [get "base", int "2"])),
            e (.call (get "log") [get "counter"])])
    [attr "export" (str "main"), attr "start"]),
  fld (.func (id "wide") none (some (sig [("w", .alias (id "word"))] [.alias (id "word")]))
    (none, [bin .mul (get "w") (int "2")]) [])]

def showVT : TValType → String
  | .alias a => "(@type $" ++ a ++ ")"
  | .ref ⟨false, .type (.id n)⟩ => s!"(ref ${n})"
  | t => showTy t
def showExports (es : List String) : String := String.join (es.map fun e => s!" (export \"{e}\")")
def showField : Text.ModuleField → String
  | .typeAlias n t => s!"(@type ${n} {showVT t})"
  | .import_ m n id (.func _ (_, some f)) _ =>
    s!"(import \"{m}\" \"{n}\" (func ${id.getD "?"}" ++
      String.join (f.params.toList.map fun (p, t) => s!" (param ${p.getD "?"} {showVT t})") ++ "))"
  | .global id ⟨mt, t⟩ init _ =>
    s!"(global ${id.getD "?"} " ++ (if mt then s!"(mut {showVT t})" else showVT t) ++ " " ++ showIs init ++ ")"
  | .func id (_, sg) locals body exps _ =>
    s!"(func ${id.getD "?"}{showExports exps}" ++
      ((sg.map fun f => String.join (f.params.toList.map fun (p, t) => s!" (param ${p.getD "?"} {showVT t})") ++
        String.join (f.results.toList.map fun t => s!" (result {showVT t})")).getD "") ++
      String.join (locals.map fun (n, t) => s!" (local ${n.getD "?"} {showVT t})") ++
      (if body.isEmpty then "" else " " ++ showIs body) ++ ")"
  | .start (.id f) => s!"(start ${f})"
  | .types g => match g.toList with
    | [(some n, { typ := .func f, .. })] =>
      s!"(type ${n} (func" ++ String.join (f.params.toList.map fun (p, t) => s!" (param ${p.getD "?"} {showVT t})") ++
        String.join (f.results.toList.map fun t => s!" (result {showVT t})") ++ "))"
    | _ => "?"
  | .elem none _ init .declare =>
    "(elem declare func" ++ String.join (init.map fun | [.refFunc (.id f)] => s!" ${f}" | _ => " ?") ++ ")"
  | _ => "?"

def showModule (m : Text.Module) : List String :=
  s!"(module ${m.name.getD ""}" :: m.fields.map showField

#guard (lowerModule demo).toOption.map showModule == some [
  "(module $demo",
  "(@type $word i64)",
  "(import \"env\" \"log\" (func $log (param $x i32)))",
  "(global $base i32 i32.const 40)",
  "(global $counter (mut i32) i32.const 0)",
  "(func $add (export \"add\") (param $x i32) (param $y i32) (result i32) local.get $x local.get $y i32.add)",
  "(func $run (export \"main\") global.get $base i32.const 2 call $add global.set $counter global.get $counter call $log)",
  "(start $run)",
  "(func $wide (param $w (@type $word)) (result (@type $word)) local.get $w i64.const 2 i64.mul)"]

/-! A function used as a value: the synthesized `<func:id>` type and the declarative
segment come after the fields, as `wax` v0.3.0 writes them:
```
(func $id (param $x i32) (result i32) (local.get $x))
(func $main (result i32) (local $g (ref $<func:id>))
  (local.set $g (ref.func $id)) (call_ref $<func:id> (i32.const 2) (local.get $g)))
(type $<func:id> (func (param $x i32) (result i32)))
(elem declare func $id)
```
-/

def funcValue : Module Loc := [
  fld (.func (id "id") none (some (sig [("x", .i32)] [.i32])) (none, [get "x"]) []),
  fld (.func (id "main") none (some (sig [] [.i32]))
    (none, [e (.let_ [(some (id "g"), none)] (some (get "id"))), e (.call (get "g") [int "2"])]) [])]

#guard (lowerModule funcValue).toOption.map showModule == some [
  "(module $",
  "(func $id (param $x i32) (result i32) local.get $x)",
  "(func $main (result i32) (local $g (ref $<func:id>)) ref.func $id local.set $g i32.const 2 local.get $g call_ref $<func:id>)",
  "(type $<func:id> (func (param $x i32) (result i32)))",
  "(elem declare func $id)"]

/-! Module-level checks: each module below is rejected by `wax` v0.3.0 with the quoted
message, and by `lowerModule` with the same one (corpus `tests/wax-full/cases`). -/

def rejectsWith (m : Module Loc) (msg : String) : Bool :=
  match lowerModule m with
  | .error e => e == msg
  | .ok _ => false

def fnE (n : String) (attrs : List Attribute) (ps : List (String × ValType) := []) (rs : List ValType := []) :
    Located (ModuleField Loc) :=
  fld (.func (id n) none (some (sig ps rs)) (none, rs.map fun _ => int "0") attrs)

#guard rejectsWith [fnE "a" [attr "export" (str "f")], fnE "b" [attr "export" (str "f")]]
  "There is already an export of name 'f'"
#guard rejectsWith [fnE "a" [attr "start"], fnE "b" [attr "start"]]
  "A module can have at most one start function"
#guard rejectsWith [fnE "init" [attr "start"] [("x", .i32)]]
  "The start function must have no parameters and no results"
#guard rejectsWith [fnE "f" [attr "optimization" (int "3")]]
  "The '#[optimization]' attribute needs a '#[priority = n]'."
#guard rejectsWith [fnE "f" [attr "likely"]] "Unknown annotation 'likely'."
#guard rejectsWith [fld (.typeAlias (id "i32") .i64)] "'i32' is a reserved built-in type name."
#guard rejectsWith [fld (.memory (id "m") .i32 (some (2, some 1)) none false [] [])]
  "maximum size should be larger than the minimal size"
#guard rejectsWith [fld (.memory (id "m") .i32 (some (1, none)) none true [] [])]
  "A shared memory must have a maximum size"
#guard rejectsWith [fnE "g" [] [] [.i32], fld (.global (id "k") false (some .i32) (e (.call (get "g") [])) [])]
  "0-0: Only constant expressions are allowed here."

-- A conditional field lowers to `moduleIf`; one whose branches declare a name
-- differently is reported, not dropped. A type error names its location.
#guard match lowerModule (demo ++ [fld (.conditional (.var ⟨"d", l⟩) ⟨[], l⟩ none)]) with
  | .ok m => m.fields.any fun | .moduleIf (.var "d") [] none => true | _ => false
  | .error _ => false
-- An alias declared differently per branch: each branch keeps its own.
#guard match lowerModule [fld (.conditional (.var ⟨"d", l⟩)
    ⟨[fld (.typeAlias (id "w") .i64)], l⟩ (some ⟨[fld (.typeAlias (id "w") .i32)], l⟩))] with
  | .ok m => m.fields.any fun
    | .moduleIf (.var "d") [.typeAlias "w" .i64] (some [.typeAlias "w" .i32]) => true
    | _ => false
  | .error _ => false
#guard match lowerModule [fld (.func (id "f") none (some (sig [] [.i32])) (none, [flt "1.5"]) [])] with
  | .error m => m.endsWith "type mismatch"
  | .ok _ => false

/-! ### Splices, the type-section check, and the reference's hash order -/

def fieldT (n : String) (t : ValType) : Located (Ident × FieldType) := ⟨(id n, ⟨false, .value t⟩), l⟩
def tyDef (n : String) (st : SubType) : Located (ModuleField Loc) := fld (.type_ [⟨(id n, st), l⟩])
def structT (fs : List (Located (Ident × FieldType))) (sup : Option String := none) (final := true) : SubType :=
  ⟨.struct fs, sup.map id, final, none, none⟩

/-- `gc/subtyping`: `type square : shape = open { .., side: f64 }` inherits `kind`. -/
def spliced : Module Loc :=
  [tyDef "shape" (structT [fieldT "kind" .i32] (final := false)),
   tyDef "square" (structT [spliceField l, fieldT "side" .f64] "shape")]

#guard match expandSplices spliced with
  | .ok [_, ⟨.type_ [⟨(_, { typ := .struct fs, .. }), _⟩], _⟩] => fs.map (·.desc.1.desc) == ["kind", "side"]
  | _ => false
#guard (lowerModule spliced).toOption.isSome
def rejectsMentioning (m : Module Loc) (part : String) : Bool :=
  match lowerModule m with
  | .error e => (e.splitOn part).length > 1
  | .ok _ => false

#guard rejectsMentioning [tyDef "t" (structT [spliceField l])] "requires a supertype"

-- A final supertype, or a subtype that drops a field, is rejected by the type-section check.
#guard rejectsWith [tyDef "a" (structT [fieldT "x" .i32]), tyDef "b" (structT [fieldT "x" .i32] "a")]
  "The type 'a' is final and cannot be extended; declare it 'open'."
#guard rejectsWith [tyDef "a" (structT [fieldT "x" .i32] (final := false)), tyDef "b" (structT [] "a")]
  "This type is not a valid subtype of 'a'."

-- `custom-descriptors/exact-imports`: the reference emits `(elem declare func $g $k $h)`.
#guard HashOrder.foldOrder ["g", "h", "k"] == ["g", "k", "h"]

/-! ### Memories, data and element segments, tables -/

def run8 (vs : List String) : DataElem := .run (.packed .i8) (vs.map (⟨·, l⟩))

-- `memory m { 70000: "ab" }` derives two 64 KiB pages; the data follows the memory.
#guard match lowerModule [fld (.memory (id "m") .i32 none none false
    [⟨some (id "d"), int "70000", [.string [97, 98]]⟩] [])] with
  | .ok { fields := [.memory _ lim none [], .data (some "d") [.str b] (.active (.id "m") [_])], .. } =>
    lim.min == 2 && b.toList == [97, 98]
  | _ => false
#guard deriveMinPages none [(some "0", [.string [0]])] == 1
#guard deriveMinPages (some 0) [(some "0x10", [run8 ["1", "2"]])] == 18

-- Data runs are range-checked like the reference's `Misc.is_int8`.
#guard rejectsMentioning [fld (.memory (id "m") .i32 none none false [] []),
  fld (.data none (.active (id "m") (int "0")) [run8 ["256"]] [])] "out of range for the data run's element type i8"
#guard rejectsMentioning [fld (.data none (.active (id "nope") (int "0")) [] [])] "The memory 'nope' is not bound."

def funcRef : RefType := ⟨true, .func⟩
def externRef : RefType := ⟨true, .extern⟩

-- A non-nullable table needs an initializer; an element segment must fit its table.
#guard rejectsWith [fld (.table (id "t") .i32 ⟨false, .func⟩ (some (1, none)) none [])]
  "A table with a non-nullable element type must have an initializer."
#guard rejectsMentioning [fld (.table (id "t") .i32 funcRef (some (1, none)) none []),
  fld (.elem (id "e") externRef (.active (id "t") (int "0")) [e .null] [])]
  "the element segment's type is not a subtype of the table element type"

-- A function referenced by an element segment is not declared again: `elem_declare`
-- lists the functions referenced only inside function bodies.
#guard match lowerModule [fnE "f" [], fnE "g" [],
    fld (.func (id "h") none (some (sig [] [])) (none, [e (.let_ [(none, none)] (some (get "f"))), e (.let_ [(none, none)] (some (get "g")))]) []),
    fld (.table (id "t") .i32 funcRef (some (2, none)) none []),
    fld (.elem (id "e") funcRef (.active (id "t") (int "0")) [get "f"] [])] with
  | .ok m => m.fields.any fun
      | .elem none _ [[.refFunc (.id "g")]] .declare => true
      | _ => false
  | .error _ => false

/-! ### Trailing values in check position (`block_contents`)

A function's or block's trailing construction takes the single result type as its
expected type, so `fn g() -> &wide { "abc"; }` builds a `wide` array, here directly
and through a nested block with omitted results. -/

def wideT : Located (ModuleField Loc) :=
  fld (.type_ [⟨(id "wide", ⟨.array ⟨true, .packed .i16⟩, none, true, none, none⟩), l⟩])
def wideRef : ValType := .ref ⟨false, .type_ (id "wide")⟩
def strE : Instr Loc := .mk (.string none [97, 98, 99]) l {}

def buildsWide (body : List (Instr Loc)) : Bool :=
  match lowerModule [wideT, fld (.func (id "g") none (some (sig [] [wideRef])) (none, body) [])] with
  | .ok m => m.fields.any fun
    | .func _ _ _ code _ _ => (preorderList code).any fun | .arrayNewFixed (.id "wide") 3 => true | _ => false
    | _ => false
  | .error _ => false

#guard buildsWide [strE]
#guard buildsWide [e (.block none ⟨[], []⟩ ⟨[strE], l⟩)]
-- Not trailing: a string bound without a type is the default string, a mismatch here.
#guard !buildsWide [e (.let_ [(some (id "s"), none)] (some strE)), get "s"]

/-! ### Exact references to defined functions (custom descriptors) -/

-- `fn g() -> &!ft { id; }` where `id` has an inline signature equal to `ft`: the
-- reference to a defined function is exact when custom descriptors are enabled.
def ftDef : Located (ModuleField Loc) :=
  fld (.type_ [⟨(id "ft", ⟨.func (sig [("x", .i32)] [.i32]), none, true, none, none⟩), l⟩])
def exactG : Module Loc :=
  [ftDef, fld (.func (id "id") none (some (sig [("x", .i32)] [.i32])) (none, [get "x"]) []),
   fld (.func (id "g") none (some (sig [] [.ref ⟨false, .exact (id "ft")⟩])) (none, [get "id"]) [])]
#guard (lowerModule exactG { features := [(.customDescriptors, true)] }).toOption.isSome
#guard (lowerModule exactG).toOption.isNone
/-! ### Recursion groups reach the gc lane

`rec { type u = {}; type v = {}; }` is one group, so `u` is not equal to a lone
`type w = {};`: a `&u` is not a `&w`. Reconstructing groups from the flat list would
split the group and identify them. -/

def emptyS : SubType := ⟨.struct [], none, true, none, none⟩
def recUV : Located (ModuleField Loc) := fld (.type_ [⟨(id "u", emptyS), l⟩, ⟨(id "v", emptyS), l⟩])
def refT (n : String) : ValType := .ref ⟨false, .type_ (id n)⟩
def passU (r : String) : Module Loc :=
  [recUV, fld (.type_ [⟨(id "w", emptyS), l⟩]),
   fld (.func (id "f") none (some (sig [("x", refT "u")] [refT r])) (none, [get "x"]) [])]
#guard (lowerModule (passU "u")).toOption.isSome
#guard (lowerModule (passU "w")).toOption.isNone
#guard match collectEnv (passU "u") with
  | .ok (_, env) => env.recGroups.take 2 == [["u", "v"], ["w"]]
  | .error _ => false

/-! ### Repeated parameter names (`check_unique_param_names`)

`fn f(x: i32, x: i32) -> i32 { x }` is rejected by `wax` v0.3.0 with "Several parameters
have the same name 'x'", not lowered (#8013). -/

#guard rejectsMentioning [fnE "f" [] [("x", .i32), ("x", .i32)] [.i32]]
  "Several parameters have the same name 'x'."
#guard rejectsMentioning [fnE "f" [] [("x", .i32), ("y", .i32), ("x", .i64)] [.i32]]
  "Several parameters have the same name 'x'."
#guard (lowerModule [fnE "f" [] [("x_1", .i32), ("x", .i32)] [.i32]]).toOption.isSome
#guard rejectsMentioning [fld (.type_ [⟨(id "ft", ⟨.func (sig [("a", .i32), ("a", .i32)] []), none, true, none, none⟩), l⟩])]
  "Several parameters have the same name 'a'."

end

end Silmaril.Wasm.Wax.Full.Lower.ModuleTests
