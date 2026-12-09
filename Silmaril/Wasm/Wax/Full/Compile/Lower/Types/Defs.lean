module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs

@[expose] public section

/-! # Lowering Wax types to the text target

The type maps of `src/lib-conversion/to_wasm.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): `index`, the `Map_types_spine`
instance (`heaptype`, `reftype`, `valtype`, `storagetype`), `functype`, `blocktype`,
`globaltype` and `subtype`, from the full Wax syntax (`Full.Syntax`) to the text instance
(`Target.Text`).

* Every type name becomes a symbolic index (`$name`), passed through `remap`. Upstream
  installs a remap (`make_type_remap`) that sends a type synthesized by the typer to a
  structurally equal declared type. The typer (T6) supplies it; it is the identity for
  modules without synthesized types.
* A value-type alias stays an alias, because WAT has aliases too.
* A struct type still carrying the `..` splice sentinel is an error. The typer expands
  splices, so a splice that reaches the lowering is a bug, not input to accept.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target

/-- `index`: a Wax type name as a symbolic text index. -/
def index (remap : String → String) (x : Ident) : TIdx := .id (remap x.desc)

def heapType (remap : String → String) : HeapType → Target.HeapType TIdx
  | .func => .func | .noFunc => .noFunc | .exn => .exn | .noExn => .noExn
  | .cont => .cont | .noCont => .noCont | .extern => .extern | .noExtern => .noExtern
  | .any => .any | .eq => .eq | .i31 => .i31 | .struct => .struct | .array => .array
  | .none => .none
  | .type_ x => .type (index remap x)
  | .exact x => .exact (index remap x)

def refType (remap : String → String) (r : RefType) : Target.RefType TIdx :=
  ⟨r.nullable, heapType remap r.typ⟩

def valType (remap : String → String) : ValType → TValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | .v128 => .v128
  | .ref r => .ref (refType remap r)
  | .alias a => .alias a.desc

def storageType (remap : String → String) : StorageType → Target.StorageType TIdx String
  | .value v => .value (valType remap v)
  | .packed .i8 => .packed .i8
  | .packed .i16 => .packed .i16

def fieldType (remap : String → String) (f : FieldType) : Target.FieldType TIdx String :=
  ⟨f.mutable, storageType remap f.typ⟩

/-- `functype`: parameter names are kept (they name the function's locals). -/
def funcType (remap : String → String) (t : FuncType) : TFuncType where
  params := (t.params.map fun p => (p.desc.1.map (·.desc), valType remap p.desc.2)).toArray
  results := (t.results.map (valType remap)).toArray

/-- `blocktype`: no type for `[] → []`, a value type for `[] → [t]`, an inline type use
otherwise. -/
def blockType (remap : String → String) (t : FuncType) : Option (BlockType Spelling.text) :=
  match t.params, t.results with
  | [], [] => none
  | [], [r] => some (.valType (valType remap r))
  | _, _ => some (.typeUse (none, some (funcType remap t)))

def globalType (remap : String → String) (mutable : Bool) (t : ValType) : Text.GlobalType :=
  ⟨mutable, valType remap t⟩

/-- `subtype`: struct fields keep their names. -/
def subType (remap : String → String) (s : SubType) : Except String (Target.SubType TIdx String) := do
  let typ ← match s.typ with
    | .func f => pure (.func (funcType remap f))
    | .struct fs =>
      if fs.any isSpliceField then throw "a `..` splice reached the lowering unexpanded"
      else pure (.struct (fs.map fun f => (some f.desc.1.desc, fieldType remap f.desc.2)).toArray)
    | .array f => pure (.array (fieldType remap f))
    | .cont x => pure (.cont (index remap x))
  return { typ, supertype := s.supertype.map (index remap), final := s.final
           descriptor := s.descriptor.map (index remap), describes := s.describes.map (index remap) }

/-- A recursion group: each member named. -/
def recType (remap : String → String) (r : RecType) : Except String (Target.RecType TIdx String) := do
  let ms ← r.mapM fun m => do return (some m.desc.1.desc, ← subType remap m.desc.2)
  return ms.toArray

end Silmaril.Wasm.Wax.Full.Lower
