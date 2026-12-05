module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Text.Defs

@[expose] public section

/-! # The text-instance module

`Ast.Text.modulefield` and `module_` of `src/lib-wasm/ast.mli` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/ast.mli)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). This is the contract between three
tracks:
* the lowering from typed Wax (`to_wasm.ml`, T8), which produces it;
* the resolver to the binary `Target.Output` (`text_to_binary.ml`, T3), which consumes it;
* the WAT printer (`output.ml`, T4), which prints it.

As upstream, the text instance keeps:
- symbolic indices and inline exports;
- type uses with inline signatures;
- value-type aliases and string globals;
- data written as typed numeric runs;
- conditional fields;
- hints on the instructions, as `hinted` nodes (the WAT `(@metadata.code.…)` annotations).

The resolver separates the payload from the metadata. Source locations are not modelled.

Conventions:
* A function or tag type use may be `(none, none)`, which denotes the empty signature,
  as upstream's `(None, Some empty)` does.
* `memoryInit` and `tableInit` carry their immediates in text order.
-/

namespace Silmaril.Wasm.Wax.Full.Target.Text

open Target

/-- `cond`: the condition of a `(@if …)` annotation (kept, not evaluated). -/
inductive CmpOp where
  | eq | ne | lt | gt | le | ge
  deriving Repr, DecidableEq, Inhabited

inductive Cond where
  | var (name : String)
  | string (s : String)
  | version (major minor patch : Nat)
  | and (cs : List Cond)
  | or (cs : List Cond)
  | not (c : Cond)
  | cmp (op : CmpOp) (a b : Cond)
  deriving Repr, Inhabited

/-- `tabletype` of the text instance. -/
abbrev TableType := Target.TableType TIdx

abbrev GlobalType := Target.GlobalType TIdx String

/-- `datavalelem`: a byte string, a typed numeric run (values as literal text), or a run
of `v128` constants. -/
inductive DataValElem where
  | str (bytes : ByteArray)
  | numList (t : StorageType TIdx String) (values : List String)
  | v128List (values : List TV128)

abbrev DataVal := List DataValElem

/-- `importdesc`. -/
inductive ImportDesc where
  | func (exact : Bool) (typ : TTypeUse)
  | memory (l : Limits)
  | table (t : TableType)
  | global (t : GlobalType)
  | tag (typ : TTypeUse)

/-- `datamode` and `elemmode`. -/
inductive DataMode where
  | passive
  | active (mem : TIdx) (offset : List TInstr)

inductive ElemMode where
  | passive
  | active (table : TIdx) (offset : List TInstr)
  | declare

/-- `tableinit`. -/
inductive TableInit where
  | default
  | expr (e : List TInstr)
  | segment (es : List (List TInstr))

/-- `modulefield`. -/
inductive ModuleField where
  | types (r : RecType TIdx String)
  | import_ (module name : String) (id : Option String) (desc : ImportDesc)
      (exports : List String)
  | importGroup1 (module : String) (items : List (String × Option String × ImportDesc))
  | importGroup2 (module : String) (desc : ImportDesc) (items : List String)
  | func (id : Option String) (typ : TTypeUse) (locals : List (Option String × TValType))
      (body : List TInstr) (exports : List String) (priority : Option Priority)
  | memory (id : Option String) (limits : Limits) (init : Option DataVal)
      (exports : List String)
  | table (id : Option String) (typ : TableType) (init : TableInit) (exports : List String)
  | tag (id : Option String) (typ : TTypeUse) (exports : List String)
  | global (id : Option String) (typ : GlobalType) (init : List TInstr) (exports : List String)
  | export (name : String) (kind : ExternKind) (index : TIdx)
  | start (f : TIdx)
  | elem (id : Option String) (typ : RefType TIdx) (init : List (List TInstr)) (mode : ElemMode)
  | data (id : Option String) (init : DataVal) (mode : DataMode)
  /-- Wax extension: a global holding a string, as an array of the given type. -/
  | stringGlobal (id : String) (typ : Option TIdx) (init : List String)
  /-- `(@feature "name")`: the module declares an optional proposal. -/
  | featureAnnotation (name : String)
  /-- `(@type $id t)`: a value-type alias; it defines no type index. -/
  | typeAlias (id : String) (typ : TValType)
  /-- `(@if c (then …) (else …))` around module fields. -/
  | moduleIf (cond : Cond) (thenFields : List ModuleField) (elseFields : Option (List ModuleField))

/-- `module_`: an optional module name and the fields. -/
structure Module where
  name : Option String := none
  fields : List ModuleField := []

end Silmaril.Wasm.Wax.Full.Target.Text
