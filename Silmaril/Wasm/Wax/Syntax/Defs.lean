module

public import Silmaril.Wasm.Types

@[expose] public section

/-! # Wax abstract syntax: the Wax Core Fragment

Wax is a Rust-like surface syntax for WebAssembly by Jérôme Vouillon
([announcement](https://tarides.com/blog/2026-11-26-wax/),
[repository](https://github.com/ocsigen/wax), [documentation](https://ocsigen.org/wax/)).
This datatype transcribes the parsed AST of the reference implementation,
`src/lib-wax/ast.mli` at tag `v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`),
restricted to the named subset **Wax Core Fragment** listed in
`docs/projects/wasm/wasm-wax.md` (not the full language; full Wax belongs under
`Silmaril.Wasm.Wax.Full`). Constructor names follow
upstream (`instr_desc`, `modulefield`); source locations, comments, branch/compilation hints,
conditional compilation and the decompiler's `expectation` field are not represented.

Value-level text is kept as written: numeric literals keep their source spelling (`int`,
`float`), and a string literal keeps its bytes (a `\xNN` escape may produce non-UTF-8 bytes,
exactly as upstream's lexer does).
-/

namespace Silmaril.Wasm.Wax

/-- `signage`: the `s`/`u` suffix of an integer operator. -/
inductive Signage where
  | signed | unsigned
  deriving DecidableEq, Repr

/-- `heaptype`: an abstract heap type or a declared type name. (`cont`/`nocont` and exact
types `&!t` are outside the fragment.) -/
inductive HeapType where
  | abs (type : AbsHeapType)
  | named (name : String)
  deriving DecidableEq, Repr

/-- `reftype`: `&t` (non-nullable) or `&?t`. -/
structure RefType where
  nullable : Bool
  heap : HeapType
  deriving DecidableEq, Repr

/-- `valtype`. A name that is not a built-in value type is a use of a value-type alias. -/
inductive ValType where
  | i32 | i64 | f32 | f64
  | ref (type : RefType)
  | alias (name : String)
  deriving DecidableEq, Repr

/-- `storagetype`. -/
inductive StorageType where
  | val (type : ValType)
  | i8 | i16
  deriving DecidableEq, Repr

/-- `fieldtype`: `mut t` or `t`. -/
structure FieldType where
  mutable : Bool
  storage : StorageType
  deriving DecidableEq, Repr

/-- `functype`: parameters with optional names, and results. -/
structure FuncType where
  params : List (Option String × ValType)
  results : List ValType
  deriving DecidableEq, Repr

/-- `comptype`. -/
inductive CompType where
  | struct (fields : List (String × FieldType))
  | array (field : FieldType)
  | func (type : FuncType)
  deriving DecidableEq, Repr

/-- `type name : super = open? comp;` (descriptors are outside the fragment). -/
structure TypeDef where
  name : String
  supertype : Option String
  final : Bool
  comp : CompType
  deriving DecidableEq, Repr

/-- `binop`. `div none` is the sign-agnostic float `/`; comparisons with `none` are the
float forms. -/
inductive Binop where
  | add | sub | mul
  | div (sign : Option Signage)
  | rem (sign : Signage)
  | and | or | xor | shl
  | shr (sign : Signage)
  | eq | ne
  | lt (sign : Option Signage)
  | gt (sign : Option Signage)
  | le (sign : Option Signage)
  | ge (sign : Option Signage)
  deriving DecidableEq, Repr

/-- `unop`. -/
inductive Unop where
  | neg | pos | not
  deriving DecidableEq, Repr

/-- The numeric families of a `Signedtype` cast. -/
inductive NumKind where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

/-- `casttype`. `signed t s strict` is `t_s`/`t_u` with an optional `_strict` suffix;
`ascribed t` is the parenthesized ascription `(e : t)`. (`&fn(…)` casts are outside the
fragment.) -/
inductive CastType where
  | val (type : ValType)
  | signed (type : NumKind) (sign : Signage) (strict : Bool)
  | ascribed (type : ValType)
  deriving DecidableEq, Repr

/-- A block type: `do T`, `do (P*) -> R*`, `if c => T`. `none` when omitted. -/
structure BlockType where
  params : List ValType
  results : List ValType
  deriving DecidableEq, Repr

/-- `instr_desc` (supported fragment). Labels are stored without their leading `'`. -/
inductive Instr where
  | block (label : Option String) (type : Option BlockType) (body : List Instr)
  | loop (label : Option String) (type : Option BlockType) (body : List Instr)
  | while_ (label : Option String) (cond : Instr) (step : Option Instr) (body : List Instr)
  | if_ (label : Option String) (type : Option BlockType) (cond : Instr)
      (thenBody : List Instr) (elseBody : Option (List Instr))
  | unreachable
  | nop
  | hole
  | null
  | get (name : String)
  | set (name : String) (op : Option Binop) (value : Instr)
  | tee (name : String) (value : Instr)
  | call (callee : Instr) (args : List Instr)
  | tailCall (callee : Instr) (args : List Instr)
  | char (c : Char)
  | string (type : Option String) (bytes : List UInt8)
  | int (text : String)
  | float (text : String)
  | cast (value : Instr) (type : CastType)
  | test (value : Instr) (type : RefType)
  | nonNull (value : Instr)
  | struct (type : Option String) (fields : List (String × Option Instr))
  | structDefault (type : Option String)
  | structGet (value : Instr) (field : String)
  | structSet (value : Instr) (field : String) (new : Instr)
  | array (type : Option String) (init length : Instr)
  | arrayDefault (type : Option String) (length : Instr)
  | arrayFixed (type : Option String) (elems : List Instr)
  | arrayGet (array index : Instr)
  | arraySet (array index value : Instr)
  | binop (op : Binop) (lhs rhs : Instr)
  | unop (op : Unop) (arg : Instr)
  | let_ (patterns : List (Option String × Option ValType)) (init : Option Instr)
  | br (label : String) (value : Option Instr)
  | brIf (label : String) (cond : Instr)
  | brTable (labels : List String) (default : String) (index : Instr)
  | brOnNull (label : String) (value : Instr)
  | brOnNonNull (label : String) (value : Instr)
  | brOnCast (label : String) (type : RefType) (value : Instr)
  | brOnCastFail (label : String) (type : RefType) (value : Instr)
  | return_ (value : Option Instr)
  | sequence (items : List Instr)
  | select (cond ifTrue ifFalse : Instr)
  deriving Repr, Inhabited

/-- An outer attribute `#[name]` or `#[name = value]` (guards are outside the fragment). -/
structure Attribute where
  name : String
  value : Option Instr
  deriving Repr

/-- `import_kind` (functions and globals). -/
inductive ImportKind where
  | func (type : Option String) (sign : Option FuncType)
  | global (mutable : Bool) (type : ValType)
  deriving Repr

/-- `import_decl`. -/
structure ImportDecl where
  name : String
  kind : ImportKind
  attributes : List Attribute
  deriving Repr

/-- `modulefield` (supported fragment). -/
inductive Field where
  | types (group : List TypeDef)
  | typeAlias (name : String) (type : ValType)
  | func (name : String) (type : Option String) (sign : Option FuncType)
      (label : Option String) (body : List Instr) (attributes : List Attribute)
  | global (name : String) (mutable : Bool) (type : Option ValType) (init : Instr)
      (attributes : List Attribute)
  | import_ (moduleName : String) (decl : ImportDecl)
  | importGroup (moduleName : String) (decls : List ImportDecl)
  deriving Repr

/-- `module_`: a list of fields. -/
abbrev Module := List Field

end Silmaril.Wasm.Wax
