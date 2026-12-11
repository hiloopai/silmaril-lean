module

public import Silmaril.Wasm.Wax.Syntax.Defs
public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # The Wax Core Fragment as a subset of full Wax: the syntax inclusion

The **Wax Core Fragment** (`Silmaril.Wasm.Wax`, `docs/projects/wasm/wasm-wax.md`) is a named
subset of Wax 0.3.0. Its abstract syntax is a restriction of the full parsed AST
(`Silmaril.Wasm.Wax.Full`, `docs/projects/wasm/wasm-wax-full.md`). This module relates the two
by a pair of executable maps:

* `embedModule l : Wax.Module → Full.Module Loc`, the **inclusion**. It is total and
  structural: every fragment constructor goes to the full constructor of the same upstream
  name, and nothing is desugared, resolved or compiled.
* `retractModule : Full.Module Loc → Option Wax.Module`, a **partial retraction**. It
  succeeds exactly on full ASTs built only from fragment constructors with default metadata,
  and returns `none` on everything else.

`Thms.lean` proves `retractModule (embedModule l m) = some (normModule m)` for every
splice-free fragment module `m`, hence injectivity up to `normModule`.

## Choices, one per difference between the two ASTs

* **Locations.** The fragment stores no source locations. The inclusion puts the single
  location `l` on every node that needs one (`Located`, `Ident`, `Instr.mk`,
  `Attribute.span`); the retraction ignores all locations. Theorems hold for every `l`.
* **Metadata the fragment cannot express** gets the value the upstream parser gives when
  the source has none: no hints (`{}`), no attribute guard, no `exact` marker on a function
  import, no `descriptor`/`describes` clause, unnamed block parameters. The retraction
  rejects any other value.
* **Omitted block types.** Upstream's parser (`blocktype` in `parser.mly`) turns an omitted
  block type into the empty function type, so `do { … }` and `do () { … }` have the same
  full AST. The fragment AST keeps them apart (`none` vs `some ⟨[], []⟩`). The inclusion is
  therefore not injective there, and `normBlockType` is the independently stated
  identification: it rewrites `some ⟨[], []⟩` to `none` and changes nothing else.
* **`br_table`.** The fragment stores the default label separately; upstream keeps it as the
  last element of the label list. The retraction rejects an empty list.
* **Function labels.** The fragment's `func … label body` is upstream's `(label, body)`.
* **Sugar and aliases** are kept, not expanded: `while`, compound `x op= e`, struct-field
  punning (`{x}` as `(x, none)`), `_ = e` as a one-pattern `let`, value-type aliases and
  numeric literal spellings map to the same upstream constructors on both sides. The
  inclusion does not desugar, so it commutes with nothing that depends on desugaring for free.
* **The `..` splice sentinel.** Full Wax marks a struct-type splice with a field named
  `".."` (`Full.spliceFieldName`). The fragment AST can hold that string as an ordinary field
  name, although the fragment parser never produces one. Such modules are outside the domain
  (`spliceFree`), and the retraction rejects splices.

## What the inclusion does not say

A syntax inclusion is not an acceptance or semantics result. Whether a full parser, typer or
lowering agrees with the fragment's on the image is stated separately below
(`ParserSound`, `LoweringSound`), as properties of full-layer functions. They are
definitions, not assumptions of any theorem in this module. `Fragment.Parse` checks the parser
law per source against the real full parser.

The maps are reusable as morphisms between syntax subsets: `retract ∘ embed` is the identity
on normal forms, which is the identity law such an arrow needs. No category is built here.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

/-! ## Inclusion: types and small syntax classes -/

/-- An identifier at the default location. -/
def ident (l : Loc) (x : String) : Ident := ⟨x, l⟩

def embedSignage : Wax.Signage → Full.Signage
  | .signed => .signed | .unsigned => .unsigned

def embedHeapType (l : Loc) : Wax.HeapType → Full.HeapType
  | .abs .any => .any | .abs .eq => .eq | .abs .i31 => .i31 | .abs .struct => .struct
  | .abs .array => .array | .abs .none => .none | .abs .func => .func
  | .abs .nofunc => .noFunc | .abs .exn => .exn | .abs .noexn => .noExn
  | .abs .extern => .extern | .abs .noextern => .noExtern
  | .named x => .type_ (ident l x)

def embedRefType (l : Loc) (r : Wax.RefType) : Full.RefType :=
  ⟨r.nullable, embedHeapType l r.heap⟩

def embedValType (l : Loc) : Wax.ValType → Full.ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64
  | .ref r => .ref (embedRefType l r)
  | .alias x => .alias (ident l x)

def embedStorageType (l : Loc) : Wax.StorageType → Full.StorageType
  | .val t => .value (embedValType l t)
  | .i8 => .packed .i8
  | .i16 => .packed .i16

def embedFieldType (l : Loc) (f : Wax.FieldType) : Full.FieldType :=
  ⟨f.mutable, embedStorageType l f.storage⟩

def embedFuncType (l : Loc) (s : Wax.FuncType) : Full.FuncType :=
  ⟨s.params.map fun (x, t) => ⟨(x.map (ident l), embedValType l t), l⟩,
   s.results.map (embedValType l)⟩

def embedCompType (l : Loc) : Wax.CompType → Full.CompType
  | .struct fs => .struct (fs.map fun (x, f) => ⟨(ident l x, embedFieldType l f), l⟩)
  | .array f => .array (embedFieldType l f)
  | .func s => .func (embedFuncType l s)

def embedTypeDef (l : Loc) (d : Wax.TypeDef) : Located (Ident × SubType) :=
  ⟨(ident l d.name,
    { typ := embedCompType l d.comp, supertype := d.supertype.map (ident l), final := d.final,
      descriptor := none, describes := none }), l⟩

/-- An omitted block type is the empty function type (upstream `blocktype`); block
parameters are unnamed (upstream `block_param_type`). -/
def embedBlockType (l : Loc) : Option Wax.BlockType → Full.FuncType
  | none => ⟨[], []⟩
  | some b => ⟨b.params.map fun t => ⟨(none, embedValType l t), l⟩, b.results.map (embedValType l)⟩

def embedNumKind : Wax.NumKind → Full.NumType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

def embedCastType (l : Loc) : Wax.CastType → Full.CastType
  | .val t => .valtype (embedValType l t)
  | .signed k s strict => .signedtype (embedNumKind k) (embedSignage s) strict
  | .ascribed t => .ascribed (embedValType l t)

def embedBinop : Wax.Binop → Full.BinOp
  | .add => .add | .sub => .sub | .mul => .mul
  | .div s => .div (s.map embedSignage) | .rem s => .rem (embedSignage s)
  | .and => .and | .or => .or | .xor => .xor | .shl => .shl
  | .shr s => .shr (embedSignage s) | .eq => .eq | .ne => .ne
  | .lt s => .lt (s.map embedSignage) | .gt s => .gt (s.map embedSignage)
  | .le s => .le (s.map embedSignage) | .ge s => .ge (s.map embedSignage)

def embedUnop : Wax.Unop → Full.UnOp
  | .neg => .neg | .pos => .pos | .not => .not

/-! ## Inclusion: instructions -/

/-- A `let` pattern: an optional name and an optional annotation. -/
def embedPattern (l : Loc) (p : Option String × Option Wax.ValType) :
    Option Ident × Option Full.ValType :=
  (p.1.map (ident l), p.2.map (embedValType l))

/-- An instruction node at location `l` with no hints. -/
def node (l : Loc) (d : InstrDesc Loc) : Full.Instr Loc := .mk d l {}

mutual

def embedInstr (l : Loc) : Wax.Instr → Full.Instr Loc
  | .block lb bt body =>
    node l (.block (lb.map (ident l)) (embedBlockType l bt) ⟨embedInstrs l body, l⟩)
  | .loop lb bt body =>
    node l (.loop (lb.map (ident l)) (embedBlockType l bt) ⟨embedInstrs l body, l⟩)
  | .while_ lb c step body =>
    node l (.while_ (lb.map (ident l)) (embedInstr l c) (embedOptInstr l step)
      ⟨embedInstrs l body, l⟩)
  | .if_ lb bt c t e =>
    node l (.if_ (lb.map (ident l)) (embedBlockType l bt) (embedInstr l c)
      ⟨embedInstrs l t, l⟩ (embedOptBlock l e))
  | .unreachable => node l .unreachable
  | .nop => node l .nop
  | .hole => node l .hole
  | .null => node l .null
  | .get x => node l (.get (ident l x))
  | .set x op v => node l (.set (ident l x) (op.map fun o => ⟨embedBinop o, l⟩) (embedInstr l v))
  | .tee x v => node l (.tee (ident l x) (embedInstr l v))
  | .call f args => node l (.call (embedInstr l f) (embedInstrs l args))
  | .tailCall f args => node l (.tailCall (embedInstr l f) (embedInstrs l args))
  | .char c => node l (.char c)
  | .string t b => node l (.string (t.map (ident l)) b)
  | .int s => node l (.int s)
  | .float s => node l (.float s)
  | .cast v t => node l (.cast (embedInstr l v) (embedCastType l t))
  | .test v t => node l (.test (embedInstr l v) (embedRefType l t))
  | .nonNull v => node l (.nonNull (embedInstr l v))
  | .struct t fs => node l (.struct (t.map (ident l)) (embedInits l fs))
  | .structDefault t => node l (.structDefault (t.map (ident l)))
  | .structGet v f => node l (.structGet (embedInstr l v) (ident l f))
  | .structSet v f w => node l (.structSet (embedInstr l v) (ident l f) (embedInstr l w))
  | .array t i n => node l (.array (t.map (ident l)) (embedInstr l i) (embedInstr l n))
  | .arrayDefault t n => node l (.arrayDefault (t.map (ident l)) (embedInstr l n))
  | .arrayFixed t es => node l (.arrayFixed (t.map (ident l)) (embedInstrs l es))
  | .arrayGet a i => node l (.arrayGet (embedInstr l a) (embedInstr l i))
  | .arraySet a i v => node l (.arraySet (embedInstr l a) (embedInstr l i) (embedInstr l v))
  | .binop o a b => node l (.binOp ⟨embedBinop o, l⟩ (embedInstr l a) (embedInstr l b))
  | .unop o a => node l (.unOp ⟨embedUnop o, l⟩ (embedInstr l a))
  | .let_ ps init => node l (.let_ (ps.map (embedPattern l)) (embedOptInstr l init))
  | .br lb v => node l (.br (ident l lb) (embedOptInstr l v))
  | .brIf lb c => node l (.brIf (ident l lb) (embedInstr l c))
  | .brTable ls d i => node l (.brTable ((ls ++ [d]).map (ident l)) (embedInstr l i))
  | .brOnNull lb v => node l (.brOnNull (ident l lb) (embedInstr l v))
  | .brOnNonNull lb v => node l (.brOnNonNull (ident l lb) (embedInstr l v))
  | .brOnCast lb t v => node l (.brOnCast (ident l lb) (embedRefType l t) (embedInstr l v))
  | .brOnCastFail lb t v =>
    node l (.brOnCastFail (ident l lb) (embedRefType l t) (embedInstr l v))
  | .return_ v => node l (.return_ (embedOptInstr l v))
  | .sequence es => node l (.sequence (embedInstrs l es))
  | .select c a b => node l (.select (embedInstr l c) (embedInstr l a) (embedInstr l b))

def embedInstrs (l : Loc) : List Wax.Instr → List (Full.Instr Loc)
  | [] => []
  | i :: is => embedInstr l i :: embedInstrs l is

def embedOptInstr (l : Loc) : Option Wax.Instr → Option (Full.Instr Loc)
  | none => none
  | some i => some (embedInstr l i)

def embedOptBlock (l : Loc) : Option (List Wax.Instr) → Option (Located (List (Full.Instr Loc)))
  | none => none
  | some is => some ⟨embedInstrs l is, l⟩

def embedInits (l : Loc) :
    List (String × Option Wax.Instr) → List (Ident × Option (Full.Instr Loc))
  | [] => []
  | (x, v) :: fs => (ident l x, embedOptInstr l v) :: embedInits l fs

end

/-! ## Inclusion: module fields -/

def embedAttribute (l : Loc) (a : Wax.Attribute) : Full.Attribute :=
  { name := a.name, value := embedOptInstr l a.value, guard := none, span := l }

def embedImportKind (l : Loc) : Wax.ImportKind → Full.ImportKind
  | .func t s => .func (t.map (ident l)) (s.map (embedFuncType l)) false
  | .global isMut t => .global isMut (embedValType l t)

def embedImportDecl (l : Loc) (d : Wax.ImportDecl) : Located Full.ImportDecl :=
  ⟨{ id := ident l d.name, kind := embedImportKind l d.kind,
     attributes := d.attributes.map (embedAttribute l) }, l⟩

/-- An import module name: UTF-8 text in the fragment, bytes in the full AST. -/
def moduleBytes (m : String) : List UInt8 := m.toUTF8.data.toList

/-- The fragment requires a module name to be valid UTF-8, as its parser does. -/
def moduleText (b : List UInt8) : Option String := String.fromUTF8? ⟨b.toArray⟩

def embedField (l : Loc) : Wax.Field → Full.ModuleField Loc
  | .types g => .type_ (g.map (embedTypeDef l))
  | .typeAlias x t => .typeAlias (ident l x) (embedValType l t)
  | .func x t s lb body attrs =>
    .func (ident l x) (t.map (ident l)) (s.map (embedFuncType l))
      (lb.map (ident l), embedInstrs l body) (attrs.map (embedAttribute l))
  | .global x isMut t init attrs =>
    .global (ident l x) isMut (t.map (embedValType l)) (embedInstr l init)
      (attrs.map (embedAttribute l))
  | .import_ m d => .import_ ⟨moduleBytes m, l⟩ (embedImportDecl l d)
  | .importGroup m ds => .importGroup ⟨moduleBytes m, l⟩ (ds.map (embedImportDecl l))

/-- **The inclusion** of the Wax Core Fragment into full Wax, with every location `l`. -/
def embedModule (l : Loc) (m : Wax.Module) : Full.Module Loc :=
  m.map fun f => ⟨embedField l f, l⟩

/-! ## Domain and identification on the fragment side -/

/-- No struct type has a field named like the full layer's splice sentinel `..`. -/
def compSpliceFree : Wax.CompType → Bool
  | .struct fs => fs.all fun f => f.1 != spliceFieldName
  | _ => true

def fieldSpliceFree : Wax.Field → Bool
  | .types g => g.all fun d => compSpliceFree d.comp
  | _ => true

/-- The domain of the inclusion: modules with no struct field named `..`. Every module the
fragment parser produces is in it (`..` is not an identifier). -/
def spliceFree (m : Wax.Module) : Bool := m.all fieldSpliceFree

/-- The identification the full AST makes and the fragment AST does not: an explicitly empty
block type `()` is the omitted one. -/
def normBlockType : Option Wax.BlockType → Option Wax.BlockType
  | some ⟨[], []⟩ => none
  | bt => bt

mutual

/-- Apply `normBlockType` at every block, loop and `if`, and change nothing else. -/
def normInstr : Wax.Instr → Wax.Instr
  | .block lb bt body => .block lb (normBlockType bt) (normInstrs body)
  | .loop lb bt body => .loop lb (normBlockType bt) (normInstrs body)
  | .while_ lb c step body => .while_ lb (normInstr c) (normOptInstr step) (normInstrs body)
  | .if_ lb bt c t e => .if_ lb (normBlockType bt) (normInstr c) (normInstrs t) (normOptBlock e)
  | .set x op v => .set x op (normInstr v)
  | .tee x v => .tee x (normInstr v)
  | .call f args => .call (normInstr f) (normInstrs args)
  | .tailCall f args => .tailCall (normInstr f) (normInstrs args)
  | .cast v t => .cast (normInstr v) t
  | .test v t => .test (normInstr v) t
  | .nonNull v => .nonNull (normInstr v)
  | .struct t fs => .struct t (normInits fs)
  | .structGet v f => .structGet (normInstr v) f
  | .structSet v f w => .structSet (normInstr v) f (normInstr w)
  | .array t i n => .array t (normInstr i) (normInstr n)
  | .arrayDefault t n => .arrayDefault t (normInstr n)
  | .arrayFixed t es => .arrayFixed t (normInstrs es)
  | .arrayGet a i => .arrayGet (normInstr a) (normInstr i)
  | .arraySet a i v => .arraySet (normInstr a) (normInstr i) (normInstr v)
  | .binop o a b => .binop o (normInstr a) (normInstr b)
  | .unop o a => .unop o (normInstr a)
  | .let_ ps init => .let_ ps (normOptInstr init)
  | .br lb v => .br lb (normOptInstr v)
  | .brIf lb c => .brIf lb (normInstr c)
  | .brTable ls d i => .brTable ls d (normInstr i)
  | .brOnNull lb v => .brOnNull lb (normInstr v)
  | .brOnNonNull lb v => .brOnNonNull lb (normInstr v)
  | .brOnCast lb t v => .brOnCast lb t (normInstr v)
  | .brOnCastFail lb t v => .brOnCastFail lb t (normInstr v)
  | .return_ v => .return_ (normOptInstr v)
  | .sequence es => .sequence (normInstrs es)
  | .select c a b => .select (normInstr c) (normInstr a) (normInstr b)
  | i@.unreachable | i@.nop | i@.hole | i@.null | i@(.get _) | i@(.char _) | i@(.string _ _)
  | i@(.int _) | i@(.float _) | i@(.structDefault _) => i

def normInstrs : List Wax.Instr → List Wax.Instr
  | [] => []
  | i :: is => normInstr i :: normInstrs is

def normOptInstr : Option Wax.Instr → Option Wax.Instr
  | none => none
  | some i => some (normInstr i)

def normOptBlock : Option (List Wax.Instr) → Option (List Wax.Instr)
  | none => none
  | some is => some (normInstrs is)

def normInits : List (String × Option Wax.Instr) → List (String × Option Wax.Instr)
  | [] => []
  | (x, v) :: fs => (x, normOptInstr v) :: normInits fs

end

def normAttribute (a : Wax.Attribute) : Wax.Attribute :=
  { a with value := normOptInstr a.value }

def normImportDecl (d : Wax.ImportDecl) : Wax.ImportDecl :=
  { d with attributes := d.attributes.map normAttribute }

def normField : Wax.Field → Wax.Field
  | .func x t s lb body attrs => .func x t s lb (normInstrs body) (attrs.map normAttribute)
  | .global x isMut t init attrs => .global x isMut t (normInstr init) (attrs.map normAttribute)
  | .import_ m d => .import_ m (normImportDecl d)
  | .importGroup m ds => .importGroup m (ds.map normImportDecl)
  | f@(.types _) | f@(.typeAlias _ _) => f

/-- An attribute whose value is absent or a literal, so it contains no block. The lowering reads
attribute values only as string literals. -/
def attrPlain (a : Wax.Attribute) : Bool :=
  match a.value with
  | none | some (.string _ _) | some (.int _) | some (.float _) | some (.char _) => true
  | some _ => false

/-- Every attribute of a field (and of its imports) is `attrPlain`. -/
def fieldAttrsPlain : Wax.Field → Bool
  | .func _ _ _ _ _ as | .global _ _ _ _ as => as.all attrPlain
  | .import_ _ d => d.attributes.all attrPlain
  | .importGroup _ ds => ds.all fun d => d.attributes.all attrPlain
  | .types _ | .typeAlias _ _ => true

/-- The fragment-side normal form: `normBlockType` everywhere. -/
def normModule (m : Wax.Module) : Wax.Module := m.map normField

/-! ## Partial retraction: types and small syntax classes -/

def retractSignage : Full.Signage → Wax.Signage
  | .signed => .signed | .unsigned => .unsigned

def retractHeapType : Full.HeapType → Option Wax.HeapType
  | .any => some (.abs .any) | .eq => some (.abs .eq) | .i31 => some (.abs .i31)
  | .struct => some (.abs .struct) | .array => some (.abs .array) | .none => some (.abs .none)
  | .func => some (.abs .func) | .noFunc => some (.abs .nofunc) | .exn => some (.abs .exn)
  | .noExn => some (.abs .noexn) | .extern => some (.abs .extern)
  | .noExtern => some (.abs .noextern)
  | .type_ x => some (.named x.desc)
  | .cont | .noCont | .exact _ => none

def retractRefType (r : Full.RefType) : Option Wax.RefType :=
  (retractHeapType r.typ).map fun h => ⟨r.nullable, h⟩

def retractValType : Full.ValType → Option Wax.ValType
  | .i32 => some .i32 | .i64 => some .i64 | .f32 => some .f32 | .f64 => some .f64
  | .ref r => (retractRefType r).map .ref
  | .alias x => some (.alias x.desc)
  | .v128 => none

def retractStorageType : Full.StorageType → Option Wax.StorageType
  | .value t => (retractValType t).map .val
  | .packed .i8 => some .i8
  | .packed .i16 => some .i16

def retractFieldType (f : Full.FieldType) : Option Wax.FieldType :=
  (retractStorageType f.typ).map fun s => ⟨f.mutable, s⟩

def retractFuncType (s : Full.FuncType) : Option Wax.FuncType := do
  let ps ← s.params.mapM fun p => (retractValType p.desc.2).map fun t => (p.desc.1.map (·.desc), t)
  let rs ← s.results.mapM retractValType
  return ⟨ps, rs⟩

def retractCompType : Full.CompType → Option Wax.CompType
  | .struct fs => do
    let fs ← fs.mapM fun f =>
      if isSpliceField f then none else (retractFieldType f.desc.2).map fun t => (f.desc.1.desc, t)
    return .struct fs
  | .array f => (retractFieldType f).map .array
  | .func s => (retractFuncType s).map .func
  | .cont _ => none

def retractTypeDef (d : Located (Ident × SubType)) : Option Wax.TypeDef := do
  let s := d.desc.2
  if s.descriptor.isSome || s.describes.isSome then none
  let c ← retractCompType s.typ
  return { name := d.desc.1.desc, supertype := s.supertype.map (·.desc), final := s.final,
           comp := c }

/-- The empty function type is the omitted block type; named block parameters are outside
the fragment. -/
def retractBlockType (s : Full.FuncType) : Option (Option Wax.BlockType) :=
  if s.params.isEmpty && s.results.isEmpty then some none else do
  let ps ← s.params.mapM fun p => if p.desc.1.isSome then none else retractValType p.desc.2
  let rs ← s.results.mapM retractValType
  return some ⟨ps, rs⟩

def retractNumType : Full.NumType → Wax.NumKind
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

def retractCastType : Full.CastType → Option Wax.CastType
  | .valtype t => (retractValType t).map .val
  | .signedtype k s strict => some (.signed (retractNumType k) (retractSignage s) strict)
  | .ascribed t => (retractValType t).map .ascribed
  | .functype _ _ => none

def retractBinop : Full.BinOp → Wax.Binop
  | .add => .add | .sub => .sub | .mul => .mul
  | .div s => .div (s.map retractSignage) | .rem s => .rem (retractSignage s)
  | .and => .and | .or => .or | .xor => .xor | .shl => .shl
  | .shr s => .shr (retractSignage s) | .eq => .eq | .ne => .ne
  | .lt s => .lt (s.map retractSignage) | .gt s => .gt (s.map retractSignage)
  | .le s => .le (s.map retractSignage) | .ge s => .ge (s.map retractSignage)

def retractUnop : Full.UnOp → Wax.Unop
  | .neg => .neg | .pos => .pos | .not => .not

/-- `br_table`: split off the default label, which upstream keeps last. -/
def splitDefault : List Label → Option (List String × String)
  | [] => none
  | ls => some ((ls.dropLast.map (·.desc)), (ls.getLast!).desc)

def retractPattern (p : Option Ident × Option Full.ValType) :
    Option (Option String × Option Wax.ValType) := do
  return (p.1.map (·.desc), ← p.2.mapM retractValType)

/-! ## Partial retraction: instructions -/

mutual

/-- Retract one instruction: `none` on any hint, or on a constructor outside the fragment. -/
def retractInstr : Full.Instr Loc → Option Wax.Instr
  | .mk d _ h => if h = {} then retractDesc d else none

def retractDesc : InstrDesc Loc → Option Wax.Instr
  | .block lb bt ⟨body, _⟩ => do
    return .block (lb.map (·.desc)) (← retractBlockType bt) (← retractInstrs body)
  | .loop lb bt ⟨body, _⟩ => do
    return .loop (lb.map (·.desc)) (← retractBlockType bt) (← retractInstrs body)
  | .while_ lb c step ⟨body, _⟩ => do
    return .while_ (lb.map (·.desc)) (← retractInstr c) (← retractOptInstr step)
      (← retractInstrs body)
  | .if_ lb bt c ⟨t, _⟩ e => do
    return .if_ (lb.map (·.desc)) (← retractBlockType bt) (← retractInstr c)
      (← retractInstrs t) (← retractOptBlock e)
  | .unreachable => some .unreachable
  | .nop => some .nop
  | .hole => some .hole
  | .null => some .null
  | .get x => some (.get x.desc)
  | .set x op v => do return .set x.desc (op.map (retractBinop ·.desc)) (← retractInstr v)
  | .tee x v => do return .tee x.desc (← retractInstr v)
  | .call f args => do return .call (← retractInstr f) (← retractInstrs args)
  | .tailCall f args => do return .tailCall (← retractInstr f) (← retractInstrs args)
  | .char c => some (.char c)
  | .string t b => some (.string (t.map (·.desc)) b)
  | .int s => some (.int s)
  | .float s => some (.float s)
  | .cast v t => do return .cast (← retractInstr v) (← retractCastType t)
  | .test v t => do return .test (← retractInstr v) (← retractRefType t)
  | .nonNull v => do return .nonNull (← retractInstr v)
  | .struct t fs => do return .struct (t.map (·.desc)) (← retractInits fs)
  | .structDefault t => some (.structDefault (t.map (·.desc)))
  | .structGet v f => do return .structGet (← retractInstr v) f.desc
  | .structSet v f w => do return .structSet (← retractInstr v) f.desc (← retractInstr w)
  | .array t i n => do return .array (t.map (·.desc)) (← retractInstr i) (← retractInstr n)
  | .arrayDefault t n => do return .arrayDefault (t.map (·.desc)) (← retractInstr n)
  | .arrayFixed t es => do return .arrayFixed (t.map (·.desc)) (← retractInstrs es)
  | .arrayGet a i => do return .arrayGet (← retractInstr a) (← retractInstr i)
  | .arraySet a i v => do
    return .arraySet (← retractInstr a) (← retractInstr i) (← retractInstr v)
  | .binOp o a b => do return .binop (retractBinop o.desc) (← retractInstr a) (← retractInstr b)
  | .unOp o a => do return .unop (retractUnop o.desc) (← retractInstr a)
  | .let_ ps init => do return .let_ (← ps.mapM retractPattern) (← retractOptInstr init)
  | .br lb v => do return .br lb.desc (← retractOptInstr v)
  | .brIf lb c => do return .brIf lb.desc (← retractInstr c)
  | .brTable ls i => do
    let (ls, d) ← splitDefault ls
    return .brTable ls d (← retractInstr i)
  | .brOnNull lb v => do return .brOnNull lb.desc (← retractInstr v)
  | .brOnNonNull lb v => do return .brOnNonNull lb.desc (← retractInstr v)
  | .brOnCast lb t v => do return .brOnCast lb.desc (← retractRefType t) (← retractInstr v)
  | .brOnCastFail lb t v => do
    return .brOnCastFail lb.desc (← retractRefType t) (← retractInstr v)
  | .return_ v => do return .return_ (← retractOptInstr v)
  | .sequence es => do return .sequence (← retractInstrs es)
  | .select c a b => do
    return .select (← retractInstr c) (← retractInstr a) (← retractInstr b)
  | .tryTable .. | .try_ .. | .tryCatch .. | .path .. | .labelled .. | .castDesc ..
  | .structDesc .. | .structDefaultDesc .. | .getDescriptor .. | .arraySegment ..
  | .dispatch .. | .match_ .. | .brOnCastDescEq .. | .brOnCastDescEqFail .. | .throw ..
  | .throwRef .. | .contNew .. | .contBind .. | .suspend .. | .resume .. | .resumeThrow ..
  | .resumeThrowRef .. | .switch .. | .on .. | .ifAnnotation .. => none

def retractInstrs : List (Full.Instr Loc) → Option (List Wax.Instr)
  | [] => some []
  | i :: is => do return (← retractInstr i) :: (← retractInstrs is)

def retractOptInstr : Option (Full.Instr Loc) → Option (Option Wax.Instr)
  | none => some none
  | some i => (retractInstr i).map some

def retractOptBlock : Option (Located (List (Full.Instr Loc))) → Option (Option (List Wax.Instr))
  | none => some none
  | some ⟨is, _⟩ => (retractInstrs is).map some

def retractInits :
    List (Ident × Option (Full.Instr Loc)) → Option (List (String × Option Wax.Instr))
  | [] => some []
  | (x, v) :: fs => do return (x.desc, ← retractOptInstr v) :: (← retractInits fs)

end

/-! ## Partial retraction: module fields -/

/-- Attributes with a conditional-compilation guard are outside the fragment. -/
def retractAttribute (a : Full.Attribute) : Option Wax.Attribute := do
  if a.guard.isSome then none
  return { name := a.name, value := ← retractOptInstr a.value }

def retractImportKind : Full.ImportKind → Option Wax.ImportKind
  | .func t s false => do return .func (t.map (·.desc)) (← s.mapM retractFuncType)
  | .global isMut t => (retractValType t).map (.global isMut)
  | .func _ _ true | .tag .. | .memory .. | .table .. => none

def retractImportDecl (d : Located Full.ImportDecl) : Option Wax.ImportDecl := do
  return { name := d.desc.id.desc, kind := ← retractImportKind d.desc.kind,
           attributes := ← d.desc.attributes.mapM retractAttribute }

def retractField : Full.ModuleField Loc → Option Wax.Field
  | .type_ g => (g.mapM retractTypeDef).map .types
  | .typeAlias x t => (retractValType t).map (.typeAlias x.desc)
  | .func x t s (lb, body) attrs => do
    return .func x.desc (t.map (·.desc)) (← s.mapM retractFuncType) (lb.map (·.desc))
      (← retractInstrs body) (← attrs.mapM retractAttribute)
  | .global x isMut t init attrs => do
    return .global x.desc isMut (← t.mapM retractValType) (← retractInstr init)
      (← attrs.mapM retractAttribute)
  | .import_ m d => do return .import_ (← moduleText m.desc) (← retractImportDecl d)
  | .importGroup m ds => do return .importGroup (← moduleText m.desc) (← ds.mapM retractImportDecl)
  | .tag .. | .memory .. | .data .. | .table .. | .elem .. | .moduleAnnotation ..
  | .conditional .. => none

/-- **The partial retraction**: the fragment module a full module denotes, if it uses only
fragment constructors with default metadata; locations are ignored. -/
def retractModule (m : Full.Module Loc) : Option Wax.Module :=
  m.mapM fun f => retractField f.desc

/-! ## The image, specified on the full side

`inImageModule` decides membership in the image of the inclusion up to locations, directly
from the shape of a full AST: only fragment constructors, default metadata, unnamed block
parameters, a non-empty `br_table`, no splice. It does not run the retraction;
`Thms.lean` proves that the two agree and that this is exactly the image. -/

def okHeapType : Full.HeapType → Bool
  | .cont | .noCont | .exact _ => false
  | _ => true

def okRefType (r : Full.RefType) : Bool := okHeapType r.typ

def okValType : Full.ValType → Bool
  | .v128 => false
  | .ref r => okRefType r
  | _ => true

def okStorageType : Full.StorageType → Bool
  | .value t => okValType t
  | .packed _ => true

def okFieldType (f : Full.FieldType) : Bool := okStorageType f.typ

def okFuncType (s : Full.FuncType) : Bool :=
  s.params.all (fun p => okValType p.desc.2) && s.results.all okValType

/-- A block type: unnamed parameters. -/
def okBlockType (s : Full.FuncType) : Bool :=
  s.params.all (fun p => p.desc.1.isNone && okValType p.desc.2) && s.results.all okValType

def okCompType : Full.CompType → Bool
  | .struct fs => fs.all fun f => !isSpliceField f && okFieldType f.desc.2
  | .array f => okFieldType f
  | .func s => okFuncType s
  | .cont _ => false

def okTypeDef (d : Located (Ident × SubType)) : Bool :=
  d.desc.2.descriptor.isNone && d.desc.2.describes.isNone && okCompType d.desc.2.typ

def okCastType : Full.CastType → Bool
  | .valtype t | .ascribed t => okValType t
  | .signedtype .. => true
  | .functype .. => false

def okPattern (p : Option Ident × Option Full.ValType) : Bool := p.2.all okValType

mutual

def inImageInstr : Full.Instr Loc → Bool
  | .mk d _ h => decide (h = {}) && inImageDesc d

def inImageDesc : InstrDesc Loc → Bool
  | .block _ bt ⟨b, _⟩ | .loop _ bt ⟨b, _⟩ => okBlockType bt && inImageInstrs b
  | .while_ _ c s ⟨b, _⟩ => inImageInstr c && inImageOptInstr s && inImageInstrs b
  | .if_ _ bt c ⟨t, _⟩ e =>
    okBlockType bt && inImageInstr c && inImageInstrs t && inImageOptBlock e
  | .unreachable | .nop | .hole | .null | .get _ | .char _ | .string _ _ | .int _ | .float _
  | .structDefault _ => true
  | .set _ _ v | .tee _ v | .nonNull v | .structGet v _ | .arrayDefault _ v | .unOp _ v
  | .brIf _ v | .brOnNull _ v | .brOnNonNull _ v => inImageInstr v
  | .call f args | .tailCall f args => inImageInstr f && inImageInstrs args
  | .cast v t => inImageInstr v && okCastType t
  | .test v t => inImageInstr v && okRefType t
  | .struct _ fs => inImageInits fs
  | .structSet a _ b | .array _ a b | .arrayGet a b | .binOp _ a b =>
    inImageInstr a && inImageInstr b
  | .arrayFixed _ es | .sequence es => inImageInstrs es
  | .arraySet a b c | .select a b c => inImageInstr a && inImageInstr b && inImageInstr c
  | .let_ ps init => ps.all okPattern && inImageOptInstr init
  | .br _ v | .return_ v => inImageOptInstr v
  | .brTable ls i => !ls.isEmpty && inImageInstr i
  | .brOnCast _ t v | .brOnCastFail _ t v => okRefType t && inImageInstr v
  | .tryTable .. | .try_ .. | .tryCatch .. | .path .. | .labelled .. | .castDesc ..
  | .structDesc .. | .structDefaultDesc .. | .getDescriptor .. | .arraySegment ..
  | .dispatch .. | .match_ .. | .brOnCastDescEq .. | .brOnCastDescEqFail .. | .throw ..
  | .throwRef .. | .contNew .. | .contBind .. | .suspend .. | .resume .. | .resumeThrow ..
  | .resumeThrowRef .. | .switch .. | .on .. | .ifAnnotation .. => false

def inImageInstrs : List (Full.Instr Loc) → Bool
  | [] => true
  | i :: is => inImageInstr i && inImageInstrs is

def inImageOptInstr : Option (Full.Instr Loc) → Bool
  | none => true
  | some i => inImageInstr i

def inImageOptBlock : Option (Located (List (Full.Instr Loc))) → Bool
  | none => true
  | some ⟨is, _⟩ => inImageInstrs is

def inImageInits : List (Ident × Option (Full.Instr Loc)) → Bool
  | [] => true
  | (_, v) :: fs => inImageOptInstr v && inImageInits fs

end

def okAttribute (a : Full.Attribute) : Bool := a.guard.isNone && inImageOptInstr a.value

def okImportKind : Full.ImportKind → Bool
  | .func _ s e => !e && s.all okFuncType
  | .global _ t => okValType t
  | .tag .. | .memory .. | .table .. => false

def okImportDecl (d : Located Full.ImportDecl) : Bool :=
  okImportKind d.desc.kind && d.desc.attributes.all okAttribute

def inImageField : Full.ModuleField Loc → Bool
  | .type_ g => g.all okTypeDef
  | .typeAlias _ t => okValType t
  | .func _ _ s (_, body) as => s.all okFuncType && inImageInstrs body && as.all okAttribute
  | .global _ _ t init as => t.all okValType && inImageInstr init && as.all okAttribute
  | .import_ m d => (moduleText m.desc).isSome && okImportDecl d
  | .importGroup m ds => (moduleText m.desc).isSome && ds.all okImportDecl
  | .tag .. | .memory .. | .data .. | .table .. | .elem .. | .moduleAnnotation ..
  | .conditional .. => false

/-- **The image of the inclusion, up to locations**, as a property of the full AST. -/
def inImageModule (m : Full.Module Loc) : Bool := m.all fun f => inImageField f.desc

end Silmaril.Wasm.Wax.Full.Fragment
