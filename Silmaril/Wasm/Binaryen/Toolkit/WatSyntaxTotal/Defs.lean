module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntax
public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderPrintable

@[expose] public section

/-! # A Core profile on which canonical WAT syntax is total

`WatProfile m` is a condition on the abstract module `m`, stated production by production and
independently of the syntax builder `Wat.moduleSyntax?`. On it, `moduleSyntax?` succeeds and its
S-expression is a `WatDocument`, so the canonical renderer prints it without a failing check
(`WatSyntaxTotal/Thms.lean`).

What the profile admits:
* every value, reference and heap type; recursion groups, sub types and composite types whose
  lists fit in `u32`;
* instructions: integer constants, float constants (every `f32`/`f64` bit pattern, including
  signed zeros, infinities and NaN sign and payload), variable and call instructions, branches (including
  `br_table`, `br_on_null`, `br_on_cast`), typed and untyped `select`, references, `throw`,
  the GC struct, array and `i31` instructions, the scalar instructions without immediates
  (integer and float arithmetic, comparisons, conversions), `call_indirect` and
  `return_call_indirect` through a function type, and `block`/`loop`/`if`/`try_table` with
  empty, value or function-type block types;
* every module field kind: types, imports, tags, memories, globals, tables, functions, data,
  element segments, start and exports, with constant expressions made of the leaf instructions
  above.

What it excludes, and why:
* memory, table, vector, lane, data and element instructions: not needed for the Wax Core
  fragment; each needs its own spelling lemmas;
* names and data strings with bytes that are not printable ASCII (or `"`, `\`): the lexical
  layer covers only literal string bytes (`WatPrintable`).
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- Numeric Core value types covered by the canonical type parser increment. -/
inductive NumVal : ValType → Prop
  | i32 : NumVal (.num (.int .i32))
  | i64 : NumVal (.num (.int .i64))
  | f32 : NumVal (.num (.float .f32))
  | f64 : NumVal (.num (.float .f64))

/-- A singleton final recursive group containing one function type. -/
def numericType (ps rs : List ValType) : RecType :=
  ⟨[⟨true, [], .func { params := ps, results := rs }⟩]⟩

/-- The module whose only field is the singleton numeric function type `numericType ps rs`. -/
def typeOnlyModule (ps rs : List ValType) : Wasm.Module where
  types := [numericType ps rs]

/-- A module containing exactly one memory field. -/
def memoryOnlyModule (m : MemoryType) : Wasm.Module where
  memories := [m]

/-- A function with a numeric type use, no locals, and one `i32.const` instruction. -/
def i32ConstFunction (type : TypeIdx) (b : BitVec IntType.i32.width) : Func :=
  ⟨type, [], [.intConst .i32 b]⟩

/-- The bounded singleton function-field family used by the production inverse. -/
def I32ConstFunction (f : Func) : Prop :=
  ∃ type b, f = i32ConstFunction type b

/-- Type-only modules covered by the canonical syntax-tree read-back increment: numeric
parameter and result lists (`NumVal`, per value type) whose lengths the text format writes as a
`u32`. -/
def NumericTypeOnly (m : Wasm.Module) : Prop :=
  ∃ ps rs, (∀ t ∈ ps, NumVal t) ∧ (∀ t ∈ rs, NumVal t) ∧
    ps.length < 2 ^ 32 ∧ rs.length < 2 ^ 32 ∧ m = typeOnlyModule ps rs

/-- Lists whose length the text format writes as a `u32`. -/
def U32Len {α : Type} (xs : List α) : Prop := xs.length < 2 ^ 32

instance {α : Type} (xs : List α) : Decidable (U32Len xs) :=
  inferInstanceAs (Decidable (xs.length < 2 ^ 32))

/-- Byte strings printed literally inside a WAT string. -/
def LiteralBytes (bs : List UInt8) : Prop :=
  (∀ b ∈ bs, Wasm.Wat.Print.literalByte b = true) ∧ U32Len bs

instance (bs : List UInt8) : Decidable (LiteralBytes bs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Names whose UTF-8 bytes are printed literally. -/
def NameOK (s : String) : Prop := LiteralBytes s.toUTF8.data.toList

instance (s : String) : Decidable (NameOK s) :=
  inferInstanceAs (Decidable (LiteralBytes s.toUTF8.data.toList))

def CompositeOK : CompositeType → Prop
  | .func ft => U32Len ft.params ∧ U32Len ft.results
  | .struct fs => U32Len fs
  | .array _ => True

def SubTypeOK (st : SubType) : Prop := U32Len st.supertypes ∧ CompositeOK st.body

def RecTypeOK (rt : RecType) : Prop := U32Len rt.types ∧ ∀ st ∈ rt.types, SubTypeOK st

/-- The type index `x` names a function type of `m`. -/
def FuncTypeAt (m : Wasm.Module) (x : TypeIdx) : Prop :=
  ∃ fin sups ft, m.typeDefinitions[x.toNat]? = some ⟨fin, sups, .func ft⟩

/-- Instructions without immediates covered by the profile. -/
inductive Nullary : Instr → Prop where
  | nop : Nullary .nop
  | unreachable : Nullary .unreachable
  | drop : Nullary .drop
  | return_ : Nullary .return_
  | refIsNull : Nullary .refIsNull
  | refAsNonNull : Nullary .refAsNonNull
  | refEq : Nullary .refEq
  | refI31 : Nullary .refI31
  | i31Get (s : Signedness) : Nullary (.i31Get s)
  | arrayLen : Nullary .arrayLen
  | externConvertAny : Nullary .externConvertAny
  | anyConvertExtern : Nullary .anyConvertExtern
  | intUnOp (t : IntType) (op : IntUnOp) (h : (Text.Core.intUnName t op).isSome) :
      Nullary (.intUnOp t op)
  | intBinOp (t : IntType) (op : IntBinOp) : Nullary (.intBinOp t op)
  | intTestOp (t : IntType) : Nullary (.intTestOp t .eqz)
  | intRelOp (t : IntType) (op : IntRelOp) : Nullary (.intRelOp t op)
  | floatUnOp (t : FloatType) (op : FloatUnOp) : Nullary (.floatUnOp t op)
  | floatBinOp (t : FloatType) (op : FloatBinOp) : Nullary (.floatBinOp t op)
  | floatRelOp (t : FloatType) (op : FloatRelOp) : Nullary (.floatRelOp t op)
  | convert (op : ConvertOp) : Nullary (.convert op)

/-- Non-structured instructions that need no module context. -/
inductive Leaf : Instr → Prop where
  | nullary {i : Instr} (h : Nullary i) : Leaf i
  | intConst (t : IntType) (b : BitVec t.width) : Leaf (.intConst t b)
  | floatConst (t : FloatType) (b : BitVec t.width) : Leaf (.floatConst t b)
  | localGet (x : LocalIdx) : Leaf (.localGet x)
  | localSet (x : LocalIdx) : Leaf (.localSet x)
  | localTee (x : LocalIdx) : Leaf (.localTee x)
  | globalGet (x : GlobalIdx) : Leaf (.globalGet x)
  | globalSet (x : GlobalIdx) : Leaf (.globalSet x)
  | call (x : FuncIdx) : Leaf (.call x)
  | br (l : LabelIdx) : Leaf (.br l)
  | brIf (l : LabelIdx) : Leaf (.brIf l)
  | brTable (ls : List LabelIdx) (l : LabelIdx) (h : U32Len (ls ++ [l])) : Leaf (.brTable ls l)
  | selectNone : Leaf (.select none)
  | selectSome (ts : List ValType) (h : U32Len ts) : Leaf (.select (some ts))
  | brOnNull (l : LabelIdx) : Leaf (.brOnNull l)
  | brOnNonNull (l : LabelIdx) : Leaf (.brOnNonNull l)
  | brOnCast (l : LabelIdx) (s t : RefType) : Leaf (.brOnCast l s t)
  | brOnCastFail (l : LabelIdx) (s t : RefType) : Leaf (.brOnCastFail l s t)
  | callRef (x : TypeIdx) : Leaf (.callRef x)
  | returnCall (x : FuncIdx) : Leaf (.returnCall x)
  | returnCallRef (x : TypeIdx) : Leaf (.returnCallRef x)
  | throw (x : TagIdx) : Leaf (.throw x)
  | refNull (h : HeapType) : Leaf (.refNull h)
  | refFunc (x : FuncIdx) : Leaf (.refFunc x)
  | refTest (r : RefType) : Leaf (.refTest r)
  | refCast (r : RefType) : Leaf (.refCast r)
  | structNew (x : TypeIdx) : Leaf (.structNew x)
  | structNewDefault (x : TypeIdx) : Leaf (.structNewDefault x)
  | structGet (s : Option Signedness) (x : TypeIdx) (f : FieldIdx) : Leaf (.structGet s x f)
  | structSet (x : TypeIdx) (f : FieldIdx) : Leaf (.structSet x f)
  | arrayNew (x : TypeIdx) : Leaf (.arrayNew x)
  | arrayNewDefault (x : TypeIdx) : Leaf (.arrayNewDefault x)
  | arrayNewFixed (x : TypeIdx) (n : Fin (2 ^ 32)) : Leaf (.arrayNewFixed x n)
  | arrayGet (s : Option Signedness) (x : TypeIdx) : Leaf (.arrayGet s x)
  | arraySet (x : TypeIdx) : Leaf (.arraySet x)
  | arrayFill (x : TypeIdx) : Leaf (.arrayFill x)
  | arrayCopy (x y : TypeIdx) : Leaf (.arrayCopy x y)

/-- Block types: empty, one value, or a function type of `m`. -/
inductive BlockOK (m : Wasm.Module) : BlockType → Prop where
  | empty : BlockOK m .empty
  | value (t : ValType) : BlockOK m (.value t)
  | typeIdx {x : TypeIdx} (h : FuncTypeAt m x) : BlockOK m (.typeIdx x)

/-- Instructions of function bodies of `m`. -/
inductive InstrOK (m : Wasm.Module) : Instr → Prop where
  | leaf {i : Instr} (h : Leaf i) : InstrOK m i
  | callIndirect (x : TableIdx) {y : TypeIdx} (h : FuncTypeAt m y) : InstrOK m (.callIndirect x y)
  | returnCallIndirect (x : TableIdx) {y : TypeIdx} (h : FuncTypeAt m y) :
      InstrOK m (.returnCallIndirect x y)
  | block {bt : BlockType} {body : List Instr} (hb : BlockOK m bt)
      (h : ∀ i ∈ body, InstrOK m i) : InstrOK m (.block bt body)
  | loop {bt : BlockType} {body : List Instr} (hb : BlockOK m bt)
      (h : ∀ i ∈ body, InstrOK m i) : InstrOK m (.loop bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hb : BlockOK m bt)
      (hl : ∀ i ∈ l, InstrOK m i) (hr : ∀ i ∈ r, InstrOK m i) : InstrOK m (.if_ bt l r)
  | tryTable {bt : BlockType} {cs : List Catch} {body : List Instr} (hb : BlockOK m bt)
      (h : ∀ i ∈ body, InstrOK m i) : InstrOK m (.tryTable bt cs body)

/-- Constant expressions: leaf instructions only. -/
def ConstOK (e : Expr) : Prop := ∀ i ∈ e, Leaf i

def ImportOK (m : Wasm.Module) (im : Import) : Prop :=
  NameOK im.moduleName ∧ NameOK im.name ∧
    match im.type with
    | .func x => FuncTypeAt m x
    | .tag x => FuncTypeAt m x
    | _ => True

def GlobalOK (g : Global) : Prop := ConstOK g.init

def TableOK (t : Table) : Prop :=
  Wat.defaultTableInit t = true ∨ (t.init ≠ [] ∧ ConstOK t.init)

def FuncOK (m : Wasm.Module) (f : Func) : Prop :=
  FuncTypeAt m f.type ∧ U32Len f.locals ∧ ∀ i ∈ f.body, InstrOK m i

def DataOK (d : Data) : Prop :=
  LiteralBytes d.bytes.data.toList ∧
    match d.mode with
    | .active _ e => ConstOK e
    | .passive => True

def ElemOK (e : Elem) : Prop :=
  U32Len e.init ∧ (∀ x ∈ e.init, ConstOK x) ∧
    match e.mode with
    | .active _ off => ConstOK off
    | _ => True

/-- A successful printable result of a syntax builder. -/
def Out (o : Option Text.SExp) : Prop := ∃ x, o = some x ∧ WatPrintable x

/-- A successful list of printable results. -/
def OutL (o : Option (List Text.SExp)) : Prop := ∃ xs, o = some xs ∧ ∀ x ∈ xs, WatPrintable x

/-- The identifier context `I` resolves every function type of `m`. -/
def CtxFor (m : Wasm.Module) (I : Text.Core.IdCtx) : Prop :=
  ∀ y, FuncTypeAt m y → ∃ ft, Wat.functionType? I y = some ft

/-- **The profile.** -/
def WatProfile (m : Wasm.Module) : Prop :=
  (∀ rt ∈ m.types, RecTypeOK rt) ∧ (∀ im ∈ m.imports, ImportOK m im) ∧
    (∀ t ∈ m.tags, FuncTypeAt m t) ∧ (∀ g ∈ m.globals, GlobalOK g) ∧
    (∀ t ∈ m.tables, TableOK t) ∧ (∀ f ∈ m.funcs, FuncOK m f) ∧
    (∀ d ∈ m.data, DataOK d) ∧ (∀ e ∈ m.elems, ElemOK e) ∧ (∀ e ∈ m.exports, NameOK e.name)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
