module

@[expose] public section

/-! # Wax abstract syntax (full layer)

The parsed abstract syntax of Wax, the Rust-like surface syntax for WebAssembly by
Jérôme Vouillon ([announcement](https://tarides.com/blog/2026-11-26-wax/),
[repository](https://github.com/ocsigen/wax)). This file transcribes **all** of the parsed AST
of the reference implementation at tag `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* `src/lib-wax/ast.mli`: instructions, attributes, imports, data, module fields;
* the `Make_types` instance of `src/lib-wasm/ast.ml` that `ast.mli` includes (heap, value,
  function, storage, field, composite, sub and recursive types);
* `Wax_wasm.Ast.cond` (conditional-compilation conditions) and `Wax_wasm.Hints.t`
  (branch and compilation hints), which the Wax AST embeds.

It lives beside the fragment AST `Silmaril.Wasm.Wax` (namespace `Silmaril.Wasm.Wax.Full`),
which it does not change. `docs/projects/wasm/wasm-wax-full.md` lists every upstream constructor
next to its Lean name and the parser production that builds it.

Representation choices, all chosen so that nothing the parser produces is lost:

* Upstream `('desc, location) annotated` is `Located α`; a `location` is a pair of byte
  offsets into the source (`Lexing.position.pos_cnum` of `lexing_bytes_positions`). Line
  numbers are recomputable from the source and are not stored.
* An instruction is parameterized by its `info` like upstream `'info instr`: the parser
  produces `Instr Loc`; a typer may refill `info`.
* OCaml `array`s are `List`s. Literals keep their source text (`Int`, `Float`, data runs).
* Every upstream constructor is present, including the ones only the typer or decompiler
  builds, so the decompiler and renderer use this AST too. Synthesized nodes are located at
  `Loc.dummy`.
* Upstream's decompiler-only field `expected : expectation` is not a field of `Instr`: parsed
  source never carries one. A decompiler puts it in the `info` parameter (`Instr DecompInfo`)
  and erases it with `Module.mapInfo DecompInfo.erase` (see "Decompiler annotations" below).
* String-valued literals (string literals, import module names, condition strings) keep their
  raw bytes, and condition version components are OCaml `int`s.
-/

namespace Silmaril.Wasm.Wax.Full

/-! ## Locations -/

/-- `location`: a half-open byte range `[start, stop)` of the source. -/
structure Loc where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `Wax_utils.Ast.dummy_loc`, the location of a synthesized node (the decompiler's `no_loc`).
Upstream uses `Lexing.dummy_pos` (offset `-1`); here it is the impossible span `[1, 0)`, which no
parsed node has (`isDummy`). -/
def Loc.dummy : Loc := ⟨1, 0⟩

/-- Whether a location is `Loc.dummy`-like: a synthesized node with no source span. -/
def Loc.isDummy (l : Loc) : Bool := l.stop < l.start

/-- `('desc, location) annotated`. -/
structure Located (α : Type) where
  desc : α
  loc : Loc
  deriving DecidableEq, BEq, Repr, Inhabited

/-- `no_loc`: a synthesized located node. -/
def Located.noLoc {α : Type} (desc : α) : Located α := ⟨desc, Loc.dummy⟩

/-- `ident`: an identifier with its source location. -/
abbrev Ident := Located String

/-- `label`. -/
abbrev Label := Ident

/-! ## Types (`Wax_wasm.Ast.Make_types` with `idx = alias = ident`) -/

/-- `heaptype`. `type_ x` is a use of a declared type, `exact x` is `&!x`. -/
inductive HeapType where
  | func | noFunc | exn | noExn | cont | noCont | extern | noExtern
  | any | eq | i31 | struct | array | none
  | type_ (idx : Ident)
  | exact (idx : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `reftype`: `&t`, `&?t`. -/
structure RefType where
  nullable : Bool
  typ : HeapType
  deriving DecidableEq, Repr, Inhabited

/-- `valtype`. `alias x` is a use of a value-type alias (`type t = v;`). -/
inductive ValType where
  | i32 | i64 | f32 | f64 | v128
  | ref (typ : RefType)
  | alias (name : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `functype`: optionally named, located parameters and results. -/
structure FuncType where
  params : List (Located (Option Ident × ValType))
  results : List ValType
  deriving DecidableEq, Repr, Inhabited

/-- `packedtype`. -/
inductive PackedType where
  | i8 | i16
  deriving DecidableEq, Repr, Inhabited

/-- `storagetype`. -/
inductive StorageType where
  | value (typ : ValType)
  | packed (typ : PackedType)
  deriving DecidableEq, Repr, Inhabited

/-- `fieldtype = storagetype muttype`. -/
structure FieldType where
  mutable : Bool
  typ : StorageType
  deriving DecidableEq, Repr, Inhabited

/-- `comptype`. A `struct` may start with the `..` splice sentinel (`spliceFieldName`). -/
inductive CompType where
  | func (typ : FuncType)
  | struct (fields : List (Located (Ident × FieldType)))
  | array (field : FieldType)
  | cont (idx : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `subtype`, with the custom-descriptors `descriptor`/`describes` clauses. -/
structure SubType where
  typ : CompType
  supertype : Option Ident
  final : Bool
  descriptor : Option Ident
  describes : Option Ident
  deriving DecidableEq, Repr, Inhabited

/-- `rectype`: the named members of a recursion group. -/
abbrev RecType := List (Located (Ident × SubType))

/-- `splice_field_name`: the reserved field name of a `..` splice (not a valid identifier). -/
def spliceFieldName : String := ".."

/-- `splice_field loc`: the `..` sentinel heading a struct definition; its type is a
placeholder (`i32`) that is never inspected. -/
def spliceField (loc : Loc) : Located (Ident × FieldType) :=
  ⟨(⟨spliceFieldName, loc⟩, { mutable := false, typ := .value .i32 }), loc⟩

/-- `is_splice_field`. -/
def isSpliceField (f : Located (Ident × FieldType)) : Bool :=
  f.desc.1.desc == spliceFieldName

/-- Address type of a memory or table: `` `I32 | `I64 ``. -/
inductive AddrType where
  | i32 | i64
  deriving DecidableEq, Repr, Inhabited

/-- Limits as parsed: `[min]` or `[min, max]`, both unsigned 64-bit. -/
abbrev Limits := UInt64 × Option UInt64

/-! ## Conditions and hints (`Wax_wasm.Ast.cond`, `Wax_wasm.Hints.t`) -/

/-- `cmp_op` of a condition. -/
inductive CmpOp where
  | eq | ne | lt | gt | le | ge
  deriving DecidableEq, Repr, Inhabited

/-- `cond`: a conditional-compilation condition (`#[if(...)]`). Version components are OCaml
native integers (`int_of_string`): 63-bit two's complement, so a hexadecimal component in
`[2^62, 2^63)` wraps to a negative value. String values are the literal's bytes. -/
inductive Cond where
  | var (name : Located String)
  | string (value : Located (List UInt8))
  | version (major minor patch : Int)
  | and (conds : List Cond)
  | or (conds : List Cond)
  | not (cond : Cond)
  | cmp (op : CmpOp) (lhs rhs : Cond)
  deriving BEq, Repr, Inhabited

/-- `'a hint`: a hint value and the span of the attribute it was written as. -/
structure Hint (α : Type) where
  value : α
  loc : Loc
  deriving DecidableEq, Repr, Inhabited

/-- `ident Hints.t`: the advisory `metadata.code.*` hints of an instruction.
`freq` is the wire byte (`0` never-opt, `127` always-opt, otherwise `1..64`);
`targets` pairs each likely callee with a whole percentage. -/
structure Hints where
  branch : Option (Hint Bool) := none
  freq : Option (Hint Nat) := none
  targets : Option (Hint (List (Ident × Nat))) := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Operators and small syntax classes -/

/-- `signage`. -/
inductive Signage where
  | signed | unsigned
  deriving DecidableEq, Repr, Inhabited

/-- `unop`: `-e`, `+e`, `!e`. -/
inductive UnOp where
  | neg | pos | not
  deriving DecidableEq, Repr, Inhabited

/-- `binop`. `div none` is `/`, `div (some s)` is `/s` or `/u`; likewise for comparisons. -/
inductive BinOp where
  | add | sub | mul
  | div (s : Option Signage)
  | rem (s : Signage)
  | and | or | xor | shl
  | shr (s : Signage)
  | eq | ne
  | lt (s : Option Signage)
  | gt (s : Option Signage)
  | le (s : Option Signage)
  | ge (s : Option Signage)
  deriving DecidableEq, Repr, Inhabited

/-- The four numeric types of a signed cast type: `` [ `I32 | `I64 | `F32 | `F64 ] ``. -/
inductive NumType where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr, Inhabited

/-- `casttype`: the target of `e as t`, or the `(e : t)` ascription. `signedtype` is one of the
twelve names `i32_s`, `i32_s_strict`, …, `f64_u` (`format_signed_type`). -/
inductive CastType where
  | valtype (typ : ValType)
  | functype (nullable : Bool) (sign : FuncType)
  | signedtype (typ : NumType) (signage : Signage) (strict : Bool)
  | ascribed (typ : ValType)
  deriving DecidableEq, Repr, Inhabited

/-- `catch` clause of a `try … catch [ … ]` (`try_table`). -/
inductive Catch where
  | catch (tag : Ident) (label : Label)
  | catchRef (tag : Ident) (label : Label)
  | catchAll (label : Label)
  | catchAllRef (label : Label)
  deriving DecidableEq, Repr, Inhabited

/-- `on_clause` of a stack-switching handler list. -/
inductive OnClause where
  | onLabel (tag : Ident) (label : Label)
  | onSwitch (tag : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `match_pattern`. -/
inductive MatchPattern where
  | matchCast (bind : Option Ident) (typ : RefType)
  | matchNull
  deriving DecidableEq, Repr, Inhabited

/-! ## Instructions -/

mutual

/-- `'info instr_desc`. Constructor names follow upstream; see the inventory in
`docs/projects/wasm/wasm-wax-full.md` for the surface syntax of each. -/
inductive InstrDesc (ι : Type) where
  | block (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
  | loop (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
  | while_ (label : Option Label) (cond : Instr ι) (step : Option (Instr ι))
      (block : Located (List (Instr ι)))
  | if_ (label : Option Label) (typ : FuncType) (cond : Instr ι)
      (ifBlock : Located (List (Instr ι))) (elseBlock : Option (Located (List (Instr ι))))
  | tryTable (label : Option Label) (typ : FuncType) (catches : List Catch)
      (block : Located (List (Instr ι)))
  /-- The deprecated legacy handler `try_legacy`. -/
  | try_ (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
      (catches : List (Ident × Located (List (Instr ι))))
      (catchAll : Option (Located (List (Instr ι))))
  /-- The structured `try { … } catch { tag => { … } … }`. -/
  | tryCatch (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
      (arms : List (TryCatchArm ι))
  | unreachable
  | nop
  | hole
  | null
  | get (x : Ident)
  /-- A qualified name `namespace::member`. -/
  | path (ns member : Ident)
  /-- `x = e` (`op = none`) or the compound `x op= e`. -/
  | set (x : Ident) (op : Option (Located BinOp)) (value : Instr ι)
  | tee (x : Ident) (value : Instr ι)
  | call (callee : Instr ι) (args : List (Instr ι))
  | tailCall (callee : Instr ι) (args : List (Instr ι))
  /-- A labelled call argument `name: e`. -/
  | labelled (name : Ident) (value : Instr ι)
  | char (c : Char)
  /-- A string literal, optionally prefixed `t#"…"` with an array type. -/
  | string (typ : Option Ident) (bytes : List UInt8)
  | int (text : String)
  | float (text : String)
  | cast (value : Instr ι) (typ : CastType)
  | castDesc (value : Instr ι) (nullable : Bool) (desc : Instr ι)
  | test (value : Instr ι) (typ : RefType)
  | nonNull (value : Instr ι)
  /-- A field value `none` is the punning shorthand `{x}` for `{x: x}`. -/
  | struct (typ : Option Ident) (fields : List (Ident × Option (Instr ι)))
  | structDefault (typ : Option Ident)
  | structDesc (desc : Instr ι) (fields : List (Ident × Option (Instr ι)))
  | structDefaultDesc (desc : Instr ι)
  | structGet (value : Instr ι) (field : Ident)
  | getDescriptor (value : Instr ι)
  | structSet (value : Instr ι) (field : Ident) (newValue : Instr ι)
  | array (typ : Option Ident) (init length : Instr ι)
  | arrayDefault (typ : Option Ident) (length : Instr ι)
  | arrayFixed (typ : Option Ident) (elems : List (Instr ι))
  | arraySegment (typ : Option Ident) (segment : Ident) (offset length : Instr ι)
  | arrayGet (array index : Instr ι)
  | arraySet (array index value : Instr ι)
  | binOp (op : Located BinOp) (lhs rhs : Instr ι)
  | unOp (op : Located UnOp) (arg : Instr ι)
  /-- `let` (and the anonymous discard `_ = e`, which is `let_ [(none, t)] (some e)`). -/
  | let_ (pats : List (Option Ident × Option ValType)) (init : Option (Instr ι))
  | br (label : Label) (value : Option (Instr ι))
  | brIf (label : Label) (cond : Instr ι)
  /-- `br_table [l₁, …, else d] e`: the default label is the last element. -/
  | brTable (labels : List Label) (index : Instr ι)
  | dispatch (index : Instr ι) (cases : List Label) (default : Label)
      (arms : List (Ident × Located (List (Instr ι))))
  | match_ (scrutinee : Instr ι) (arms : List (MatchPattern × Located (List (Instr ι))))
      (default : Located (List (Instr ι)))
  | brOnNull (label : Label) (value : Instr ι)
  | brOnNonNull (label : Label) (value : Instr ι)
  | brOnCast (label : Label) (typ : RefType) (value : Instr ι)
  | brOnCastFail (label : Label) (typ : RefType) (value : Instr ι)
  | brOnCastDescEq (label : Label) (nullable : Bool) (value desc : Instr ι)
  | brOnCastDescEqFail (label : Label) (nullable : Bool) (value desc : Instr ι)
  | throw (tag : Ident) (args : List (Instr ι))
  | throwRef (value : Instr ι)
  | contNew (typ : Ident) (value : Instr ι)
  | contBind (src dst : Ident) (args : List (Instr ι))
  | suspend (tag : Ident) (args : List (Instr ι))
  | resume (typ : Ident) (handlers : List OnClause) (args : List (Instr ι))
  | resumeThrow (typ tag : Ident) (handlers : List OnClause) (args : List (Instr ι))
  | resumeThrowRef (typ : Ident) (handlers : List OnClause) (args : List (Instr ι))
  | switch (typ tag : Ident) (args : List (Instr ι))
  /-- The postfix handler clause `e on [ … ]` as parsed (folded by the typer). -/
  | on (value : Instr ι) (handlers : List OnClause)
  | return_ (value : Option (Instr ι))
  | sequence (instrs : List (Instr ι))
  | select (cond ifTrue ifFalse : Instr ι)
  /-- A statement-level `#[if(c)] { … } #[else] { … }` group. -/
  | ifAnnotation (cond : Cond) (thenBody : Located (List (Instr ι)))
      (elseBody : Option (Located (List (Instr ι))))

/-- `'info instr`: a description, its `info` (the source location after parsing) and its hints.
Upstream's fourth field, the decompiler-only `expected`, is carried in `info` instead: see
`DecompInfo`. -/
inductive Instr (ι : Type) where
  | mk (desc : InstrDesc ι) (info : ι) (hints : Hints)

/-- `'info trycatch_arm`. `tag = none` is the trailing catch-all; `types` is empty as parsed. -/
inductive TryCatchArm (ι : Type) where
  | mk (tag : Option Ident) (ref : Bool) (types : List ValType) (body : Located (List (Instr ι)))

end

deriving instance Repr for InstrDesc, Instr, TryCatchArm
deriving instance BEq for InstrDesc, Instr, TryCatchArm

namespace Instr

/-- The instruction's description. -/
def desc {ι} : Instr ι → InstrDesc ι
  | .mk d _ _ => d

/-- The instruction's `info`. -/
def info {ι} : Instr ι → ι
  | .mk _ i _ => i

/-- The instruction's hints. -/
def hints {ι} : Instr ι → Hints
  | .mk _ _ h => h

/-- An instruction as the parser builds it (`with_loc`): no hints. -/
def ofDesc {ι} (desc : InstrDesc ι) (info : ι) : Instr ι := .mk desc info {}

/-- `no_loc_instr`: a synthesized instruction with no source location and no hints. -/
def noLoc (desc : InstrDesc Loc) : Instr Loc := ofDesc desc Loc.dummy

end Instr

/-! ## Changing the `info` of instructions

`mapInfo f` rewrites every instruction's `info` with `f`, keeping descriptions and hints. It is
how an extended annotation is attached (`Loc → DecompInfo`) and erased (`DecompInfo.erase`). -/

mutual

/-- Map the `info` of an instruction and of all its sub-instructions. -/
def InstrDesc.mapInfo {ι κ : Type} (f : ι → κ) : InstrDesc ι → InstrDesc κ
  | .block x0 x1 x2 => .block x0 x1 (Instr.mapInfoBlock f x2)
  | .loop x0 x1 x2 => .loop x0 x1 (Instr.mapInfoBlock f x2)
  | .while_ x0 x1 x2 x3 =>
    .while_ x0 (Instr.mapInfo f x1) (Instr.mapInfoOpt f x2) (Instr.mapInfoBlock f x3)
  | .if_ x0 x1 x2 x3 x4 =>
    .if_ x0 x1 (Instr.mapInfo f x2) (Instr.mapInfoBlock f x3) (Instr.mapInfoBlockOpt f x4)
  | .tryTable x0 x1 x2 x3 => .tryTable x0 x1 x2 (Instr.mapInfoBlock f x3)
  | .try_ x0 x1 x2 x3 x4 =>
    .try_ x0 x1 (Instr.mapInfoBlock f x2) (Instr.mapInfoLabelled f x3) (Instr.mapInfoBlockOpt f x4)
  | .tryCatch x0 x1 x2 x3 =>
    .tryCatch x0 x1 (Instr.mapInfoBlock f x2) (TryCatchArm.mapInfoList f x3)
  | .unreachable => .unreachable
  | .nop => .nop
  | .hole => .hole
  | .null => .null
  | .get x0 => .get x0
  | .path x0 x1 => .path x0 x1
  | .set x0 x1 x2 => .set x0 x1 (Instr.mapInfo f x2)
  | .tee x0 x1 => .tee x0 (Instr.mapInfo f x1)
  | .call x0 x1 => .call (Instr.mapInfo f x0) (Instr.mapInfoList f x1)
  | .tailCall x0 x1 => .tailCall (Instr.mapInfo f x0) (Instr.mapInfoList f x1)
  | .labelled x0 x1 => .labelled x0 (Instr.mapInfo f x1)
  | .char x0 => .char x0
  | .string x0 x1 => .string x0 x1
  | .int x0 => .int x0
  | .float x0 => .float x0
  | .cast x0 x1 => .cast (Instr.mapInfo f x0) x1
  | .castDesc x0 x1 x2 => .castDesc (Instr.mapInfo f x0) x1 (Instr.mapInfo f x2)
  | .test x0 x1 => .test (Instr.mapInfo f x0) x1
  | .nonNull x0 => .nonNull (Instr.mapInfo f x0)
  | .struct x0 x1 => .struct x0 (Instr.mapInfoFields f x1)
  | .structDefault x0 => .structDefault x0
  | .structDesc x0 x1 => .structDesc (Instr.mapInfo f x0) (Instr.mapInfoFields f x1)
  | .structDefaultDesc x0 => .structDefaultDesc (Instr.mapInfo f x0)
  | .structGet x0 x1 => .structGet (Instr.mapInfo f x0) x1
  | .getDescriptor x0 => .getDescriptor (Instr.mapInfo f x0)
  | .structSet x0 x1 x2 => .structSet (Instr.mapInfo f x0) x1 (Instr.mapInfo f x2)
  | .array x0 x1 x2 => .array x0 (Instr.mapInfo f x1) (Instr.mapInfo f x2)
  | .arrayDefault x0 x1 => .arrayDefault x0 (Instr.mapInfo f x1)
  | .arrayFixed x0 x1 => .arrayFixed x0 (Instr.mapInfoList f x1)
  | .arraySegment x0 x1 x2 x3 => .arraySegment x0 x1 (Instr.mapInfo f x2) (Instr.mapInfo f x3)
  | .arrayGet x0 x1 => .arrayGet (Instr.mapInfo f x0) (Instr.mapInfo f x1)
  | .arraySet x0 x1 x2 => .arraySet (Instr.mapInfo f x0) (Instr.mapInfo f x1) (Instr.mapInfo f x2)
  | .binOp x0 x1 x2 => .binOp x0 (Instr.mapInfo f x1) (Instr.mapInfo f x2)
  | .unOp x0 x1 => .unOp x0 (Instr.mapInfo f x1)
  | .let_ x0 x1 => .let_ x0 (Instr.mapInfoOpt f x1)
  | .br x0 x1 => .br x0 (Instr.mapInfoOpt f x1)
  | .brIf x0 x1 => .brIf x0 (Instr.mapInfo f x1)
  | .brTable x0 x1 => .brTable x0 (Instr.mapInfo f x1)
  | .dispatch x0 x1 x2 x3 => .dispatch (Instr.mapInfo f x0) x1 x2 (Instr.mapInfoLabelled f x3)
  | .match_ x0 x1 x2 =>
    .match_ (Instr.mapInfo f x0) (Instr.mapInfoMatchArms f x1) (Instr.mapInfoBlock f x2)
  | .brOnNull x0 x1 => .brOnNull x0 (Instr.mapInfo f x1)
  | .brOnNonNull x0 x1 => .brOnNonNull x0 (Instr.mapInfo f x1)
  | .brOnCast x0 x1 x2 => .brOnCast x0 x1 (Instr.mapInfo f x2)
  | .brOnCastFail x0 x1 x2 => .brOnCastFail x0 x1 (Instr.mapInfo f x2)
  | .brOnCastDescEq x0 x1 x2 x3 => .brOnCastDescEq x0 x1 (Instr.mapInfo f x2) (Instr.mapInfo f x3)
  | .brOnCastDescEqFail x0 x1 x2 x3 =>
    .brOnCastDescEqFail x0 x1 (Instr.mapInfo f x2) (Instr.mapInfo f x3)
  | .throw x0 x1 => .throw x0 (Instr.mapInfoList f x1)
  | .throwRef x0 => .throwRef (Instr.mapInfo f x0)
  | .contNew x0 x1 => .contNew x0 (Instr.mapInfo f x1)
  | .contBind x0 x1 x2 => .contBind x0 x1 (Instr.mapInfoList f x2)
  | .suspend x0 x1 => .suspend x0 (Instr.mapInfoList f x1)
  | .resume x0 x1 x2 => .resume x0 x1 (Instr.mapInfoList f x2)
  | .resumeThrow x0 x1 x2 x3 => .resumeThrow x0 x1 x2 (Instr.mapInfoList f x3)
  | .resumeThrowRef x0 x1 x2 => .resumeThrowRef x0 x1 (Instr.mapInfoList f x2)
  | .switch x0 x1 x2 => .switch x0 x1 (Instr.mapInfoList f x2)
  | .on x0 x1 => .on (Instr.mapInfo f x0) x1
  | .return_ x0 => .return_ (Instr.mapInfoOpt f x0)
  | .sequence x0 => .sequence (Instr.mapInfoList f x0)
  | .select x0 x1 x2 => .select (Instr.mapInfo f x0) (Instr.mapInfo f x1) (Instr.mapInfo f x2)
  | .ifAnnotation x0 x1 x2 =>
    .ifAnnotation x0 (Instr.mapInfoBlock f x1) (Instr.mapInfoBlockOpt f x2)

/-- `InstrDesc.mapInfo` on one instruction, also mapping its own `info`. -/
def Instr.mapInfo {ι κ : Type} (f : ι → κ) : Instr ι → Instr κ
  | .mk d i h => .mk (InstrDesc.mapInfo f d) (f i) h

/-- `Instr.mapInfo` on an optional instruction. -/
def Instr.mapInfoOpt {ι κ : Type} (f : ι → κ) : Option (Instr ι) → Option (Instr κ)
  | none => none
  | some i => some (Instr.mapInfo f i)

/-- `Instr.mapInfo` on a list. -/
def Instr.mapInfoList {ι κ : Type} (f : ι → κ) : List (Instr ι) → List (Instr κ)
  | [] => []
  | i :: is => Instr.mapInfo f i :: Instr.mapInfoList f is

/-- `Instr.mapInfo` on a located block. -/
def Instr.mapInfoBlock {ι κ :
    Type} (f : ι → κ) : Located (List (Instr ι)) → Located (List (Instr κ))
  | ⟨is, l⟩ => ⟨Instr.mapInfoList f is, l⟩

/-- `Instr.mapInfo` on an optional located block. -/
def Instr.mapInfoBlockOpt {ι κ : Type} (f : ι → κ) :
    Option (Located (List (Instr ι))) → Option (Located (List (Instr κ)))
  | none => none
  | some b => some (Instr.mapInfoBlock f b)

/-- `Instr.mapInfo` on labelled blocks (`try_legacy` catches, `dispatch` arms). -/
def Instr.mapInfoLabelled {ι κ : Type} (f : ι → κ) :
    List (Ident × Located (List (Instr ι))) → List (Ident × Located (List (Instr κ)))
  | [] => []
  | (x, b) :: rest => (x, Instr.mapInfoBlock f b) :: Instr.mapInfoLabelled f rest

/-- `Instr.mapInfo` on `match` arms. -/
def Instr.mapInfoMatchArms {ι κ : Type} (f : ι → κ) :
    List (MatchPattern × Located (List (Instr ι))) →
      List (MatchPattern × Located (List (Instr κ)))
  | [] => []
  | (p, b) :: rest => (p, Instr.mapInfoBlock f b) :: Instr.mapInfoMatchArms f rest

/-- `Instr.mapInfo` on struct-literal fields. -/
def Instr.mapInfoFields {ι κ : Type} (f : ι → κ) :
    List (Ident × Option (Instr ι)) → List (Ident × Option (Instr κ))
  | [] => []
  | (x, e) :: rest => (x, Instr.mapInfoOpt f e) :: Instr.mapInfoFields f rest

/-- `Instr.mapInfo` on structured-`try` arms. -/
def TryCatchArm.mapInfoList {ι κ : Type} (f : ι → κ) :
    List (TryCatchArm ι) → List (TryCatchArm κ)
  | [] => []
  | .mk t r ts b :: rest => .mk t r ts (Instr.mapInfoBlock f b) :: TryCatchArm.mapInfoList f rest

end

/-! ## Decompiler annotations

Upstream `instr` has a fourth field, `expected : expectation`, beside `desc`, `info` and
`hints`. Its whole lifetime is inside decompilation (Wax 0.3.0, `src/bin/main.ml`
`wat_to_wax`/`wasm_to_wax`):

1. `From_wasm.module_` sets it on the nodes it emits: `Recorded t` for the type the source
   opcode states, `Contextual` when it deliberately makes no claim.
2. `Typing.f ~width_check:`Repair` (``Report` under `--debug width-check`) compares it with the
   inferred type, and pins a mismatching value with an identity cast. The cast is ordinary
   syntax, so after this step the claim is redundant.
3. `Typing.erase_types` and the printer drop it. It is never printed, so re-parsing the output
   gives `Unset` everywhere.

Two other readers exist upstream. `To_wasm` uses a recorded width only as a fallback when it
lowers a decompiled AST in memory, without a re-parse; that fallback never fires on parsed source.
The typer also uses it to keep a cast whose operand still needs a width pin.

So the claim is not part of the source language, and parsed source carries none: `Instr Loc`
has no such field. A decompiler instead instantiates the `info` parameter with `DecompInfo`,
which pairs the location with the claim, and erases it with `Module.mapInfo DecompInfo.erase`
once the width reconciliation has run. Proof obligations about recompilation are stated about
the erased `Module Loc`, which is exactly what a re-parse of the printed output produces. -/

/-- `expectation`: the decompiler's claim about the type of the value a node produces. -/
inductive Expectation where
  /-- No producer considered the node: parsed source, and nodes synthesized after decompilation. -/
  | unset
  /-- The producer deliberately made no claim: the width comes from context, or the value is a
  reference. -/
  | contextual
  /-- The type the decompiled Wasm opcode states. -/
  | recorded (typ : ValType)
  deriving DecidableEq, Repr, Inhabited

/-- The `info` of a decompiled instruction: upstream's `info` (a location) together with its
`expected` field. -/
structure DecompInfo where
  loc : Loc
  expected : Expectation := .unset
  deriving DecidableEq, Repr, Inhabited

/-- Attach an empty claim to a location (`expected = Unset`). -/
def DecompInfo.ofLoc (l : Loc) : DecompInfo := { loc := l }

/-- Erase the claim, keeping the location: the step after width reconciliation. -/
def DecompInfo.erase (d : DecompInfo) : Loc := d.loc

/-! ## Module fields -/

/-- `attribute`: `#[name]`, `#[name = e]`, optionally guarded `#[export = "f", if(c)]`. -/
structure Attribute where
  name : String
  value : Option (Instr Loc)
  guard : Option (Located Cond)
  span : Loc
  deriving BEq, Repr

/-- `import_kind`. -/
inductive ImportKind where
  | func (typ : Option Ident) (sign : Option FuncType) (exact : Bool)
  | global (mutable : Bool) (typ : ValType)
  | tag (typ : Option Ident) (sign : Option FuncType)
  | memory (addressType : AddrType) (limits : Option Limits) (pageSizeLog2 : Option Nat)
      (shared : Bool)
  | table (addressType : AddrType) (reftype : RefType) (limits : Option Limits)
  deriving DecidableEq, Repr, Inhabited

/-- `import_decl`. -/
structure ImportDecl where
  id : Ident
  kind : ImportKind
  attributes : List Attribute
  deriving BEq, Repr

/-- `V128.shape`. -/
inductive V128Shape where
  | i8x16 | i16x8 | i32x4 | i64x2 | f32x4 | f64x2
  deriving DecidableEq, Repr, Inhabited

/-- `V128.t`: a lane group `shape(c₁, …)` with its components' source text. -/
structure V128 where
  shape : V128Shape
  components : List String
  deriving DecidableEq, Repr, Inhabited

/-- `data_elem`: one element of a data segment's contents. -/
inductive DataElem where
  | string (bytes : List UInt8)
  | run (typ : StorageType) (values : List (Located String))
  | v128 (values : List (Located V128))
  deriving DecidableEq, Repr, Inhabited

/-- `'info memdata`: a data segment declared inside a memory body. -/
structure MemData (ι : Type) where
  name : Option Ident
  offset : Instr ι
  init : List DataElem
  deriving BEq, Repr

/-- `'info datamode`. -/
inductive DataMode (ι : Type) where
  | passive
  | active (memory : Ident) (offset : Instr ι)
  deriving BEq, Repr

/-- `'info elemmode`. -/
inductive ElemMode (ι : Type) where
  | passive
  | active (table : Ident) (offset : Instr ι)
  deriving BEq, Repr

/-- `'info modulefield`. -/
inductive ModuleField (ι : Type) where
  | type_ (rec : RecType)
  | typeAlias (name : Ident) (typ : ValType)
  | func (name : Ident) (typ : Option Ident) (sign : Option FuncType)
      (body : Option Label × List (Instr ι)) (attributes : List Attribute)
  | global (name : Ident) (mutable : Bool) (typ : Option ValType) (init : Instr ι)
      (attributes : List Attribute)
  | tag (name : Ident) (typ : Option Ident) (sign : Option FuncType)
      (attributes : List Attribute)
  | memory (name : Ident) (addressType : AddrType) (limits : Option Limits)
      (pageSizeLog2 : Option Nat) (shared : Bool) (data : List (MemData ι))
      (attributes : List Attribute)
  | data (name : Option Ident) (mode : DataMode ι) (init : List DataElem)
      (attributes : List Attribute)
  | table (name : Ident) (addressType : AddrType) (reftype : RefType) (limits : Option Limits)
      (init : Option (Instr ι)) (attributes : List Attribute)
  | elem (name : Ident) (reftype : RefType) (mode : ElemMode ι) (init : List (Instr ι))
      (attributes : List Attribute)
  | import_ (module_ : Located (List UInt8)) (decl : Located ImportDecl)
  | importGroup (module_ : Located (List UInt8)) (decls : List (Located ImportDecl))
  /-- A module-level inner attribute `#![name = e]`. -/
  | moduleAnnotation (attributes : List Attribute)
  /-- A field-level `#[if(c)] { … } #[else] { … }` group. -/
  | conditional (cond : Cond) (thenFields : Located (List (Located (ModuleField ι))))
      (elseFields : Option (Located (List (Located (ModuleField ι)))))
  deriving BEq, Repr

/-- `'info module_`. The parser produces `Module Loc`. -/
abbrev Module (ι : Type) := List (Located (ModuleField ι))

/-- `Instr.mapInfo` on a memory's data segment. -/
def MemData.mapInfo {ι κ : Type} (f : ι → κ) : MemData ι → MemData κ
  | ⟨n, o, i⟩ => ⟨n, Instr.mapInfo f o, i⟩

/-- `Instr.mapInfo` on a data mode. -/
def DataMode.mapInfo {ι κ : Type} (f : ι → κ) : DataMode ι → DataMode κ
  | .passive => .passive
  | .active m o => .active m (Instr.mapInfo f o)

/-- `Instr.mapInfo` on an element mode. -/
def ElemMode.mapInfo {ι κ : Type} (f : ι → κ) : ElemMode ι → ElemMode κ
  | .passive => .passive
  | .active t o => .active t (Instr.mapInfo f o)

mutual

/-- Map the `info` of every instruction in a module field. Attribute values are always
`Instr Loc` upstream and are left unchanged. -/
def ModuleField.mapInfo {ι κ : Type} (f : ι → κ) : ModuleField ι → ModuleField κ
  | .type_ r => .type_ r
  | .typeAlias n t => .typeAlias n t
  | .func n t s (l, b) as => .func n t s (l, Instr.mapInfoList f b) as
  | .global n m t i as => .global n m t (Instr.mapInfo f i) as
  | .tag n t s as => .tag n t s as
  | .memory n a l p sh d as => .memory n a l p sh (d.map (MemData.mapInfo f)) as
  | .data n m i as => .data n (DataMode.mapInfo f m) i as
  | .table n a r l i as => .table n a r l (Instr.mapInfoOpt f i) as
  | .elem n r m i as => .elem n r (ElemMode.mapInfo f m) (Instr.mapInfoList f i) as
  | .import_ m d => .import_ m d
  | .importGroup m ds => .importGroup m ds
  | .moduleAnnotation as => .moduleAnnotation as
  | .conditional c t e =>
    .conditional c (ModuleField.mapInfoBlock f t) (ModuleField.mapInfoBlockOpt f e)

/-- `ModuleField.mapInfo` on a list of located fields. -/
def ModuleField.mapInfoList {ι κ : Type} (f : ι → κ) :
    List (Located (ModuleField ι)) → List (Located (ModuleField κ))
  | [] => []
  | ⟨x, l⟩ :: rest => ⟨ModuleField.mapInfo f x, l⟩ :: ModuleField.mapInfoList f rest

/-- `ModuleField.mapInfo` on a located branch of a conditional. -/
def ModuleField.mapInfoBlock {ι κ : Type} (f : ι → κ) :
    Located (List (Located (ModuleField ι))) → Located (List (Located (ModuleField κ)))
  | ⟨xs, l⟩ => ⟨ModuleField.mapInfoList f xs, l⟩

/-- `ModuleField.mapInfo` on an optional `#[else]` branch. -/
def ModuleField.mapInfoBlockOpt {ι κ : Type} (f : ι → κ) :
    Option (Located (List (Located (ModuleField ι)))) →
      Option (Located (List (Located (ModuleField κ))))
  | none => none
  | some b => some (ModuleField.mapInfoBlock f b)

end

/-- Map the `info` of every instruction of a module (`DecompInfo.erase`, a typer's types, …). -/
def Module.mapInfo {ι κ : Type} (f : ι → κ) (m : Module ι) : Module κ :=
  ModuleField.mapInfoList f m

end Silmaril.Wasm.Wax.Full
