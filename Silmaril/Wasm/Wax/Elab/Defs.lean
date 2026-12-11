module

public import Silmaril.Wasm.Wax.Desugar.Defs
public import Silmaril.Wasm.Wax.Elab.Fuel.Defs
public import Silmaril.Wasm.Modules
public import Silmaril.Wasm.Text.ValuesExamplesLemmas

@[expose] public section

/-! # Wax elaboration: the AST to a Core 3.0 module

`lower : Wax.Module → Except String Wasm.Module` is the executable counterpart of the
reference implementation's typer plus `src/lib-conversion/to_wasm.ml` (Wax `v0.3.0`) on the
supported fragment. The target is the repository's Core 3.0 abstract syntax
(`Silmaril.Wasm.Module`), so the existing certified binary encoder and WAT printer apply.

Choices that reproduce the reference compiler's observable output (checked against the
`wax` 0.3.0 release binary, see `docs/projects/wasm/wasm-wax.md`):

* index spaces: explicit types in source order; imports first (in source order), then
  definitions; locals after the parameters, one fresh local per `let`, in source order (a
  multi-value `let` allocates its locals right to left, in the order of its `local.set`s);
* function types: a signature reuses the first explicit non-recursive final function type
  with the same parameters and results, otherwise an implicit type is appended after the
  explicit ones, in the order imports and then functions first use it;
* numeric literals are *flexible*: they take the type their context requires (an
  annotation, the other operand, a parameter, a result), defaulting to `i32` (or `i64`
  above `0xFFFF_FFFF`, `f64` for float literals); `-` of a literal is a negative constant;
* `x op= e` is `get x; e; op; set x`; `-e` on an integer is `0 - e`; `!e` is `eqz` on
  integers and `ref.is_null` on references; `==`/`!=` on references are `ref.eq` (`!=`
  followed by `i32.eqz`);
* `while c { b }` is `loop $l (if c (then b (br $l)))` and with a continue-expression
  `'l: while c : (s) { b }` is `loop (if c (then (block $l b) s (br 1)))`;
* struct literals evaluate their fields in declaration order.

This elaborator selects instructions from operand types and checks those types, but it is
not a complete Wasm validator: its subtyping and stack checks are those needed for the
fragment, and full validation of the output is a separate judgement.
-/

namespace Silmaril.Wasm.Wax

namespace Elab

abbrev Code := List Wasm.Instr

def VT.i32 : Wasm.ValType := .num (.int .i32)
def VT.i64 : Wasm.ValType := .num (.int .i64)
def VT.f32 : Wasm.ValType := .num (.float .f32)
def VT.f64 : Wasm.ValType := .num (.float .f64)

/-- A declared type: its name, Wasm definition, recursion-group size, and field names. -/
structure TypeEntry where
  name : String
  sub : Wasm.SubType
  groupSize : Nat
  fieldNames : List String
  deriving Repr

/-- Module-level environment. -/
structure Env where
  types : Array TypeEntry := #[]
  aliases : List (String × ValType) := []
  funcs : Array (String × Wasm.FuncType) := #[]
  globals : Array (String × Wasm.GlobalType) := #[]

/-- Mutable elaboration state: implicit function types and the current function's locals. -/
structure St where
  implicitTypes : Array Wasm.FuncType := #[]
  locals : Array Wasm.ValType := #[]
  numParams : Nat := 0

abbrev M := ReaderT Env (StateT St (Except String))

def fail {α : Type} (msg : String) : M α := throw msg

def lookupIdx {α : Type} (xs : Array (String × α)) (x : String) : Option (Nat × α) :=
  (xs.toList.zipIdx.find? fun ((n, _), _) => n == x).map fun ((_, a), i) => (i, a)

def typeIdx? (x : String) : M (Option Nat) := do
  return (← read).types.toList.findIdx? (·.name == x)

def idx {k : IndexKind} (n : Nat) : M (Idx k) :=
  match Idx.ofNat? n with
  | some i => pure i
  | none => fail "index out of range"

/-! ## Types -/

def resolveHeap : HeapType → M Wasm.HeapType
  | .abs h => pure (.abstract h)
  | .named x => do
    match ← typeIdx? x with
    | some i => return .typeIdx (← idx i)
    | none => fail s!"unknown type '{x}'"

def resolveRef (r : RefType) : M Wasm.RefType := do
  return ⟨r.nullable, ← resolveHeap r.heap⟩

def resolveVal : Nat → ValType → M Wasm.ValType
  | _, .i32 => pure VT.i32
  | _, .i64 => pure VT.i64
  | _, .f32 => pure VT.f32
  | _, .f64 => pure VT.f64
  | _, .ref r => return .ref (← resolveRef r)
  | 0, .alias x => fail s!"type alias '{x}' is cyclic"
  | n + 1, .alias x => do
    match (← read).aliases.lookup x with
    | some t => resolveVal n t
    | none => fail s!"unknown value type '{x}'"

def valType (t : ValType) : M Wasm.ValType := do
  resolveVal ((← read).aliases.length + 1) t

def storageType : StorageType → M Wasm.StorageType
  | .i8 => pure (.packed .i8)
  | .i16 => pure (.packed .i16)
  | .val t => return .val (← valType t)

def fieldType (f : FieldType) : M Wasm.FieldType := do
  return ⟨if f.mutable then .var else .const, ← storageType f.storage⟩

def funcType (f : FuncType) : M Wasm.FuncType := do
  return ⟨← f.params.mapM (valType ·.2), ← f.results.mapM valType⟩

def compType : CompType → M Wasm.CompositeType
  | .struct fs => return .struct (← fs.mapM (fieldType ·.2))
  | .array f => return .array (← fieldType f)
  | .func f => return .func (← funcType f)

def entry (i : Nat) : M TypeEntry := do
  match (← read).types[i]? with
  | some e => pure e
  | none => fail "unknown type index"

/-- The type index of a signature: the first explicit singleton final function type with
the same signature, else an implicit type. -/
def typeUse (ft : Wasm.FuncType) : M Nat := do
  let env ← read
  match env.types.toList.findIdx? fun e =>
      e.groupSize == 1 && e.sub.final_ && e.sub.supertypes.isEmpty && e.sub.body == .func ft with
  | some i => return i
  | none =>
    let st ← get
    match st.implicitTypes.toList.findIdx? (· == ft) with
    | some j => return env.types.size + j
    | none =>
      set { st with implicitTypes := st.implicitTypes.push ft }
      return env.types.size + st.implicitTypes.size

/-! ## Subtyping (for the fragment) -/

def declaredSupers (fuel : Nat) (i : Nat) : M (List Nat) := do
  match fuel with
  | 0 => return [i]
  | fuel + 1 =>
    let e ← entry i
    match e.sub.supertypes with
    | [s] => return i :: (← declaredSupers fuel s.toNat)
    | _ => return [i]

def compKind (i : Nat) : M String := do
  return match (← entry i).sub.body with
    | .struct _ => "struct" | .array _ => "array" | .func _ => "func"

def heapSub (a b : Wasm.HeapType) : M Bool := do
  if a == b then return true
  match a, b with
  | .abstract x, .abstract y =>
    return match x, y with
      | .none, .any | .none, .eq | .none, .i31 | .none, .struct | .none, .array => true
      | .i31, .any | .i31, .eq | .struct, .any | .struct, .eq => true
      | .array, .any | .array, .eq | .eq, .any => true
      | .nofunc, .func | .noextern, .extern | .noexn, .exn => true
      | _, _ => false
  | .typeIdx i, .abstract y =>
    let k ← compKind i.toNat
    return match k, y with
      | "struct", .struct | "struct", .eq | "struct", .any => true
      | "array", .array | "array", .eq | "array", .any => true
      | "func", .func => true
      | _, _ => false
  | .abstract x, .typeIdx j =>
    let k ← compKind j.toNat
    return match x, k with
      | .none, "struct" | .none, "array" | .nofunc, "func" => true
      | _, _ => false
  | .typeIdx i, .typeIdx j =>
    return (← declaredSupers ((← read).types.size) i.toNat).contains j.toNat

def valSub (a b : Wasm.ValType) : M Bool := do
  if a == b then return true
  match a, b with
  | .ref x, .ref y => return (!x.nullable || y.nullable) && (← heapSub x.heap y.heap)
  | _, _ => return false

def showVal : Wasm.ValType → String
  | .num (.int .i32) => "i32" | .num (.int .i64) => "i64"
  | .num (.float .f32) => "f32" | .num (.float .f64) => "f64"
  | .vec _ => "v128"
  | .ref ⟨n, _⟩ => if n then "&?_" else "&_"

def expectSub (a b : Wasm.ValType) : M Unit := do
  unless ← valSub a b do
    fail s!"type mismatch: this produces a value of type {showVal a}, but type {showVal b} is expected"

/-! ## Literals -/

def digitValue (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- The value of an integer literal (`num` or `0x hexnum`, underscores ignored). -/
def intValue (s : String) : Nat :=
  match s.toList with
  | '0' :: 'x' :: ds => ds.foldl (fun n c => if c == '_' then n else n * 16 + digitValue c) 0
  | ds => ds.foldl (fun n c => if c == '_' then n else n * 10 + digitValue c) 0

/-- Float bits of a literal spelling, read with the WAT literal relation `Text.FN`
(`ValuesExamples.fn_iff`); Wax float spellings are WAT float spellings. -/
def floatBits (t : FloatType) (text : String) : M (BitVec t.width) :=
  match (Text.ValuesExamples.fnCands t text.toList).head? with
  | some b => pure b
  | none => fail s!"invalid float literal '{text}'"

/-- A numeric constant of type `t` from a literal (`neg` for a preceding `-`). -/
def literal (t : Wasm.ValType) (isFloat : Bool) (text : String) (neg : Bool) : M Code := do
  match t with
  | .num (.int it) =>
    if isFloat then fail "a float literal cannot have an integer type"
    let n := intValue text
    if n ≥ 2 ^ it.width then fail s!"integer literal {text} does not fit in {showVal t}"
    if neg && n > 2 ^ (it.width - 1) then
      -- Past the signed minimum, negation is `0 - n` (upstream does not fold it).
      return [.intConst it 0, .intConst it (BitVec.ofNat it.width n), .intBinOp it .sub]
    let v : Int := if neg then -(n : Int) else n
    return [.intConst it (BitVec.ofInt it.width v)]
  | .num (.float ft) =>
    return [.floatConst ft (← floatBits ft (if neg then "-" ++ text else text))]
  | _ => fail s!"a numeric literal cannot have type {showVal t}"

/-- Flexible expressions: their numeric type comes from context. -/
def flexible : Instr → Bool
  | .int _ | .float _ => true
  | .unop .neg e | .unop .pos e => flexible e
  | .binop op a b =>
    !(op matches .eq | .ne | .lt _ | .gt _ | .le _ | .ge _) && flexible a && flexible b
  | _ => false

/-- The default type of a flexible expression. -/
def defaultType : Instr → Wasm.ValType
  | .float _ => VT.f64
  | .int s => let n := intValue s
    if n < 2 ^ 32 then VT.i32 else if n < 2 ^ 64 then VT.i64 else VT.f64
  | .unop _ e => defaultType e
  | .binop _ a b =>
    let x := defaultType a
    let y := defaultType b
    if x == VT.f64 || y == VT.f64 then VT.f64 else if x == VT.i64 || y == VT.i64 then VT.i64
    else VT.i32
  | _ => VT.i32

def isNum : Wasm.ValType → Bool
  | .num _ => true
  | _ => false

/-! ## Operators -/

def sign : Signage → Signedness
  | .signed => .signed
  | .unsigned => .unsigned

def binopCode (op : Binop) (t : Wasm.ValType) : M Code :=
  match t, op with
  | .num (.int it), .add => pure [.intBinOp it .add]
  | .num (.int it), .sub => pure [.intBinOp it .sub]
  | .num (.int it), .mul => pure [.intBinOp it .mul]
  | .num (.int it), .div (some s) => pure [.intBinOp it (.div (sign s))]
  | .num (.int it), .rem s => pure [.intBinOp it (.rem (sign s))]
  | .num (.int it), .and => pure [.intBinOp it .and]
  | .num (.int it), .or => pure [.intBinOp it .or]
  | .num (.int it), .xor => pure [.intBinOp it .xor]
  | .num (.int it), .shl => pure [.intBinOp it .shl]
  | .num (.int it), .shr s => pure [.intBinOp it (.shr (sign s))]
  | .num (.int it), .eq => pure [.intRelOp it .eq]
  | .num (.int it), .ne => pure [.intRelOp it .ne]
  | .num (.int it), .lt (some s) => pure [.intRelOp it (.lt (sign s))]
  | .num (.int it), .gt (some s) => pure [.intRelOp it (.gt (sign s))]
  | .num (.int it), .le (some s) => pure [.intRelOp it (.le (sign s))]
  | .num (.int it), .ge (some s) => pure [.intRelOp it (.ge (sign s))]
  | .num (.float ft), .add => pure [.floatBinOp ft .add]
  | .num (.float ft), .sub => pure [.floatBinOp ft .sub]
  | .num (.float ft), .mul => pure [.floatBinOp ft .mul]
  | .num (.float ft), .div none => pure [.floatBinOp ft .div]
  | .num (.float ft), .eq => pure [.floatRelOp ft .eq]
  | .num (.float ft), .ne => pure [.floatRelOp ft .ne]
  | .num (.float ft), .lt none => pure [.floatRelOp ft .lt]
  | .num (.float ft), .gt none => pure [.floatRelOp ft .gt]
  | .num (.float ft), .le none => pure [.floatRelOp ft .le]
  | .num (.float ft), .ge none => pure [.floatRelOp ft .ge]
  | .ref _, .eq => pure [.refEq]
  | .ref _, .ne => pure [.refEq, .intTestOp .i32 .eqz]
  | _, _ => fail s!"This operator cannot be applied to operands of type {showVal t}."

def isComparison : Binop → Bool
  | .eq | .ne | .lt _ | .gt _ | .le _ | .ge _ => true
  | _ => false

/-- Method-style numeric operations `x.m()` / `x.m(y)`: arity, result, code. -/
def methodCode (m : String) (t : Wasm.ValType) : Option (Nat × Wasm.ValType × Code) :=
  match t, m with
  | .num (.int it), "clz" => some (0, t, [.intUnOp it .clz])
  | .num (.int it), "ctz" => some (0, t, [.intUnOp it .ctz])
  | .num (.int it), "popcnt" => some (0, t, [.intUnOp it .popcnt])
  | .num (.int it), "extend8_s" => some (0, t, [.intUnOp it (.extend .i8)])
  | .num (.int it), "extend16_s" => some (0, t, [.intUnOp it (.extend .i16)])
  | .num (.int .i64), "extend32_s" => some (0, t, [.intUnOp .i64 (.extend .i32)])
  | .num (.int it), "rotl" => some (1, t, [.intBinOp it .rotl])
  | .num (.int it), "rotr" => some (1, t, [.intBinOp it .rotr])
  | .num (.float ft), "abs" => some (0, t, [.floatUnOp ft .abs])
  | .num (.float ft), "sqrt" => some (0, t, [.floatUnOp ft .sqrt])
  | .num (.float ft), "ceil" => some (0, t, [.floatUnOp ft .ceil])
  | .num (.float ft), "floor" => some (0, t, [.floatUnOp ft .floor])
  | .num (.float ft), "trunc" => some (0, t, [.floatUnOp ft .trunc])
  | .num (.float ft), "nearest" => some (0, t, [.floatUnOp ft .nearest])
  | .num (.float ft), "min" => some (1, t, [.floatBinOp ft .min])
  | .num (.float ft), "max" => some (1, t, [.floatBinOp ft .max])
  | .num (.float ft), "copysign" => some (1, t, [.floatBinOp ft .copysign])
  | .num (.float .f32), "to_bits" => some (0, VT.i32, [.convert (.reinterpretInt .f32)])
  | .num (.float .f64), "to_bits" => some (0, VT.i64, [.convert (.reinterpretInt .f64)])
  | .num (.int .i32), "from_bits" => some (0, VT.f32, [.convert (.reinterpretFloat .i32)])
  | .num (.int .i64), "from_bits" => some (0, VT.f64, [.convert (.reinterpretFloat .i64)])
  | _, _ => none

def intType : NumKind → Option IntType
  | .i32 => some .i32 | .i64 => some .i64 | _ => none

def floatType : NumKind → Option FloatType
  | .f32 => some .f32 | .f64 => some .f64 | _ => none

def numKindType : NumKind → Wasm.ValType
  | .i32 => VT.i32 | .i64 => VT.i64 | .f32 => VT.f32 | .f64 => VT.f64

/-- `e as t_s` / `t_u` on a numeric operand of type `src`. -/
def signedCastCode (src : Wasm.ValType) (k : NumKind) (s : Signage) (strict : Bool) :
    M Code :=
  match src, intType k, floatType k with
  | .num (.float ft), some it, _ =>
    pure [.convert (if strict then .trunc ft it (sign s) else .truncSat ft it (sign s))]
  | .num (.int .i32), some .i64, _ => pure [.convert (.extend (sign s))]
  | .num (.int it), _, some ft => pure [.convert (.convert it ft (sign s))]
  | _, _, _ => fail s!"invalid conversion from {showVal src}"

/-- `e as t` on a numeric operand. -/
def plainCastCode (src dst : Wasm.ValType) : M Code := do
  if src == dst then return []
  match src, dst with
  | .num (.int .i64), .num (.int .i32) => pure [.convert .wrap]
  | .num (.float .f64), .num (.float .f32) => pure [.convert .demote]
  | .num (.float .f32), .num (.float .f64) => pure [.convert .promote]
  | _, _ => fail s!"invalid conversion from {showVal src} to {showVal dst}"

/-! ## Function context -/

/-- A label: its name and the types a branch to it carries. -/
structure Label where
  name : Option String
  types : List Wasm.ValType

structure FCtx where
  vars : List (String × Nat × Wasm.ValType) := []
  labels : List Label := []
  results : List Wasm.ValType := []

def allocLocal (t : Wasm.ValType) : M Nat := do
  let st ← get
  set { st with locals := st.locals.push t }
  return st.numParams + st.locals.size

def labelIdx (ctx : FCtx) (l : String) : M (Nat × List Wasm.ValType) :=
  match ctx.labels.zipIdx.find? (fun (lab, _) => lab.name == some l) with
  | some (lab, i) => pure (i, lab.types)
  | none => fail s!"unknown label '{l}'"

/-- A variable: a local (`true`) or a global, with its index and type. -/
def lookupVar (ctx : FCtx) (x : String) : M (Bool × Nat × Wasm.ValType × Bool) := do
  match ctx.vars.lookup x with
  | some (i, t) => return (true, i, t, true)
  | none =>
    match lookupIdx (← read).globals x with
    | some (i, g) => return (false, i, g.value, g.mutability == .var)
    | none => fail s!"unknown variable '{x}'"

def getCode (isLocal : Bool) (i : Nat) : M Wasm.Instr := do
  if isLocal then return .localGet (← idx i) else return .globalGet (← idx i)

def setCode (isLocal : Bool) (i : Nat) : M Wasm.Instr := do
  if isLocal then return .localSet (← idx i) else return .globalSet (← idx i)

def structInfo (t : Wasm.ValType) : M (Nat × List String × List Wasm.FieldType) := do
  match t with
  | .ref ⟨_, .typeIdx i⟩ =>
    let e ← entry i.toNat
    match e.sub.body with
    | .struct fs => return (i.toNat, e.fieldNames, fs)
    | _ => fail "not a struct type"
  | _ => fail "not a struct reference"

def arrayInfo (t : Wasm.ValType) : M (Nat × Wasm.FieldType) := do
  match t with
  | .ref ⟨_, .typeIdx i⟩ =>
    match (← entry i.toNat).sub.body with
    | .array f => return (i.toNat, f)
    | _ => fail "not an array type"
  | _ => fail "not an array reference"

def blockTypeOf : List Wasm.ValType → M Wasm.BlockType
  | [] => pure .empty
  | [t] => pure (.value t)
  | _ => fail "unsupported: multi-value block types are outside the formalized fragment"

def namedType (x : String) : M Nat := do
  match ← typeIdx? x with
  | some i => pure i
  | none => fail s!"unknown type '{x}'"

/-- The type named by a literal prefix, or the expected reference type. -/
def literalType (name : Option String) (exp : Option Wasm.ValType) : M Nat := do
  match name, exp with
  | some x, _ => namedType x
  | none, some (.ref ⟨_, .typeIdx i⟩) => return i.toNat
  | none, _ => fail "cannot infer the type of this literal; add a type prefix"

/-- Reorder struct-literal fields to declaration order (upstream evaluates them in
declaration order). -/
def orderFields (names : List String) (provided : List (String × Option Instr)) :
    M (List (String × Instr)) := do
  if provided.length != names.length then fail "a struct literal must give every field"
  names.mapM fun n => do
    match provided.lookup n with
    | some (some e) => pure (n, e)
    | some none => pure (n, .get n)
    | none => fail s!"missing field '{n}'"

mutual

/-- A value expression (one result) under an optional expected type. -/
def value (fuel : Nat) (ctx : FCtx) (e : Instr) (exp : Option Wasm.ValType) :
    M (Code × Wasm.ValType) := do
  match fuel with
  | 0 => fail "expression too deeply nested"
  | fuel + 1 =>
  match e with
  | .int s | .float s | .unop .neg (.int s) | .unop .neg (.float s) =>
    let isFloat := e matches .float _ | .unop _ (.float _)
    let neg := e matches .unop .neg _
    let t := match exp with
      | some t => if isNum t then t else defaultType e
      | none => defaultType e
    return (← literal t isFloat s neg, t)
  | .char c => return ([.intConst .i32 (BitVec.ofNat 32 c.toNat)], VT.i32)
  | .unop .pos a => value fuel ctx a exp
  | .unop .neg a =>
    let (c, t) ← value fuel ctx a exp
    match t with
    | .num (.int it) => return ([.intConst it 0] ++ c ++ [.intBinOp it .sub], t)
    | .num (.float ft) => return (c ++ [.floatUnOp ft .neg], t)
    | _ => fail "This operator cannot be applied to a reference."
  | .unop .not a =>
    let (c, t) ← value fuel ctx a none
    match t with
    | .num (.int it) => return (c ++ [.intTestOp it .eqz], VT.i32)
    | .ref _ => return (c ++ [.refIsNull], VT.i32)
    | _ => fail "This operator cannot be applied to a float."
  | .binop op a b =>
    let cmp := isComparison op
    let expOperand := if cmp then none else exp
    let (ca, cb, t) ←
      if !flexible a then
        let (ca, t) ← value fuel ctx a none
        let (cb, tb) ← value fuel ctx b (some t)
        if isNum t then expectSub tb t
        pure (ca, cb, t)
      else if !flexible b then
        let (cb, t) ← value fuel ctx b none
        let (ca, _) ← value fuel ctx a (some t)
        pure (ca, cb, t)
      else
        let t := match expOperand with
          | some t => if isNum t then t else defaultType e
          | none => defaultType e
        let (ca, _) ← value fuel ctx a (some t)
        let (cb, _) ← value fuel ctx b (some t)
        pure (ca, cb, t)
    let code ← binopCode op t
    return (ca ++ cb ++ code, if cmp then VT.i32 else t)
  | .hole => fail "unsupported: holes '_' are outside the Wax Core Fragment"
  | .string _ _ => fail "unsupported: string literals as values are outside the Wax Core Fragment"
  | .get x =>
    if (ctx.vars.lookup x).isNone && (lookupIdx (← read).globals x).isNone &&
        (lookupIdx (← read).funcs x).isSome then
      fail s!"unsupported: function references ('{x}' as a value) are outside the Wax Core Fragment"
    let (isLocal, i, t, _) ← lookupVar ctx x
    return ([← getCode isLocal i], t)
  | .tee x v =>
    match ctx.vars.lookup x with
    | some (i, t) =>
      let (c, tv) ← value fuel ctx v (some t)
      expectSub tv t
      return (c ++ [.localTee (← idx i)], t)
    | none => fail s!"':=' applies to local variables only ('{x}')"
  | .null =>
    match exp with
    | some (.ref r) => return ([.refNull r.heap], .ref ⟨true, r.heap⟩)
    | _ => fail "null requires a reference type from its context"
  | .cast a (.ascribed t) =>
    let t ← valType t
    let (c, ta) ← value fuel ctx a (some t)
    expectSub ta t
    return (c, t)
  | .cast a (.val t) =>
    let t ← valType t
    match t with
    | .ref r =>
      let saved ← get
      let probe ← tryCatch (some <$> value fuel ctx a none) (fun _ => pure none)
      set saved
      if flexible a || probe.map (·.2) == some VT.i32 then
        -- `i32 as &i31` boxes the integer.
        if r.heap == .abstract .i31 then
          let (c, _) ← value fuel ctx a (some VT.i32)
          return (c ++ [.refI31], .ref ⟨false, .abstract .i31⟩)
      let (c, ta) ← value fuel ctx a none
      let isExtern (h : Wasm.HeapType) : Bool := h == .abstract .extern || h == .abstract .noextern
      match ta with
      | .ref src =>
        if isExtern src.heap && !isExtern r.heap then
          -- `extern as &T`: internalize, then cast unless the target is `any` itself.
          let conv : Code := [.anyConvertExtern]
          let t' : Wasm.RefType := ⟨src.nullable, .abstract .any⟩
          if r.heap == .abstract .any && (r.nullable || !src.nullable) then
            return (c ++ conv, .ref t')
          return (c ++ conv ++ [.refCast r], .ref r)
        if !isExtern src.heap && isExtern r.heap then
          -- `any as &extern`: externalize.
          return (c ++ [.externConvertAny], .ref ⟨src.nullable, .abstract .extern⟩)
        return (c ++ [.refCast r], .ref r)
      | _ => return (c ++ [.refCast r], .ref r)
    | _ =>
      if flexible a then
        let (c, _) ← value fuel ctx a (some t)
        return (c, t)
      let (c, ta) ← value fuel ctx a none
      return (c ++ (← plainCastCode ta t), t)
  | .cast a (.signed k s strict) =>
    let dst := numKindType k
    let ext : Code := if k == .i64 then [.convert (.extend (sign s))] else []
    -- `(e as i32) as i64_s` with `e : i64` is `i64.extend32_s` (`to_wasm.ml`, the fusion
    -- before `default_cast`); an unsigned widening or an `i32` source falls through.
    let fused ← match a, k, s with
      | .cast inner (.val .i32), .i64, .signed =>
        let saved ← get
        let probe ← tryCatch (some <$> value fuel ctx inner none) (fun _ => pure none)
        match probe with
        | some (c, t) =>
          if t == VT.i64 then pure (some (c ++ [Wasm.Instr.intUnOp .i64 (.extend .i32)]))
          else do set saved; pure none
        | none => do set saved; pure none
      | _, _, _ => pure none
    if let some c := fused then return (c, dst)
    match a with
    | .structGet r f =>
      let (cr, tr) ← value fuel ctx r none
      let (ti, names, fs) ← structInfo tr
      match names.findIdx? (· == f) with
      | some fi =>
        match fs[fi]? with
        | some ⟨_, .packed _⟩ =>
          if !(k == .i32 || k == .i64) then fail "invalid conversion of a packed field"
          return (cr ++ [.structGet (some (sign s)) (← idx ti) (← idx fi)] ++ ext, dst)
        | _ => castValue fuel ctx a dst k s strict
      | none => fail s!"unknown field '{f}'"
    | .arrayGet r i =>
      let (cr, tr) ← value fuel ctx r none
      let (ti, ft) ← arrayInfo tr
      match ft.storage with
      | .packed _ =>
        if !(k == .i32 || k == .i64) then fail "invalid conversion of a packed element"
        let (ci, _) ← value fuel ctx i (some VT.i32)
        return (cr ++ ci ++ [.arrayGet (some (sign s)) (← idx ti)] ++ ext, dst)
      | _ => castValue fuel ctx a dst k s strict
    | _ => castValue fuel ctx a dst k s strict
  | .test a r =>
    let (c, _) ← value fuel ctx a none
    return (c ++ [.refTest (← resolveRef r)], VT.i32)
  | .nonNull a =>
    let (c, t) ← value fuel ctx a none
    match t with
    | .ref r => return (c ++ [.refAsNonNull], .ref ⟨false, r.heap⟩)
    | _ => fail "'!' applies to references"
  | .structGet r f =>
    let (cr, tr) ← value fuel ctx r none
    let (ti, names, fs) ← structInfo tr
    match names.findIdx? (· == f), (names.findIdx? (· == f)).bind (fs[·]?) with
    | some fi, some ⟨_, .val ft⟩ => return (cr ++ [.structGet none (← idx ti) (← idx fi)], ft)
    | some _, some ⟨_, .packed _⟩ =>
      fail "a packed field must be read with 'as i32_s' or 'as i32_u'"
    | _, _ => fail s!"unknown field '{f}'"
  | .arrayGet r i =>
    let (cr, tr) ← value fuel ctx r none
    let (ti, ft) ← arrayInfo tr
    let (ci, _) ← value fuel ctx i (some VT.i32)
    match ft.storage with
    | .val t => return (cr ++ ci ++ [.arrayGet none (← idx ti)], t)
    | .packed _ => fail "a packed element must be read with 'as i32_s' or 'as i32_u'"
  | .call (.structGet r m) args =>
    let (cr, tr) ← value fuel ctx r none
    if m == "length" && args.isEmpty then
      let _ ← arrayInfo tr
      return (cr ++ [.arrayLen], VT.i32)
    match methodCode m tr with
    | some (n, res, code) =>
      if args.length != n then fail s!"method '{m}' expects {n} argument(s)"
      let cs ← args.mapM fun a => do return (← value fuel ctx a (some tr)).1
      return (cr ++ cs.flatten ++ code, res)
    | none => fail s!"unsupported: method or field call '{m}' (call_ref) is outside the fragment"
  | .struct name fields =>
    let given := fields.map (·.1)
    let byFields := (← read).types.toList.zipIdx.filter fun (te, _) =>
      (te.sub.body matches .struct _) && te.fieldNames.length == given.length &&
        given.all te.fieldNames.contains
    let ti ← match name, byFields with
      | none, [(_, i)] => pure i
      | _, _ => literalType name exp
    let tr : Wasm.ValType := .ref ⟨false, .typeIdx (← idx ti)⟩
    let (_, names, fs) ← structInfo tr
    let ordered ← orderFields names fields
    let cs ← (ordered.zip fs).mapM fun ((_, v), ft) => do
      return (← value fuel ctx v (some ft.storage.unpacked)).1
    return (cs.flatten ++ [.structNew (← idx ti)], tr)
  | .structDefault name =>
    let ti ← literalType name exp
    return ([.structNewDefault (← idx ti)], .ref ⟨false, .typeIdx (← idx ti)⟩)
  | .array name init len =>
    let ti ← literalType name exp
    let tr : Wasm.ValType := .ref ⟨false, .typeIdx (← idx ti)⟩
    let (_, ft) ← arrayInfo tr
    let (ci, _) ← value fuel ctx init (some ft.storage.unpacked)
    let (cl, _) ← value fuel ctx len (some VT.i32)
    return (ci ++ cl ++ [.arrayNew (← idx ti)], tr)
  | .arrayDefault name len =>
    let ti ← literalType name exp
    let (cl, _) ← value fuel ctx len (some VT.i32)
    return (cl ++ [.arrayNewDefault (← idx ti)], .ref ⟨false, .typeIdx (← idx ti)⟩)
  | .arrayFixed name elems =>
    let ti ← literalType name exp
    let tr : Wasm.ValType := .ref ⟨false, .typeIdx (← idx ti)⟩
    let (_, ft) ← arrayInfo tr
    let cs ← elems.mapM fun v => do return (← value fuel ctx v (some ft.storage.unpacked)).1
    if h : elems.length < 2 ^ 32 then
      return (cs.flatten ++ [Wasm.Instr.arrayNewFixed (← idx ti) ⟨elems.length, h⟩], tr)
    else fail "array literal too long"
  | .select c a b =>
    let (ca, t) ← if flexible a && !flexible b then
        let (cb, t) ← value fuel ctx b exp
        let (ca, _) ← value fuel ctx a (some t)
        pure ((ca, cb), t)
      else
        let (ca, t) ← value fuel ctx a exp
        let (cb, tb) ← value fuel ctx b (some t)
        expectSub tb t
        pure ((ca, cb), t)
    let (cc, _) ← value fuel ctx c (some VT.i32)
    let sel : Wasm.Instr := if isNum t then .select none else .select (some [t])
    return (ca.1 ++ ca.2 ++ cc ++ [sel], t)
  | .brOnNull l a =>
    let (c, t) ← value fuel ctx a none
    let (d, _) ← labelIdx ctx l
    match t with
    | .ref r => return (c ++ [.brOnNull (← idx d)], .ref ⟨false, r.heap⟩)
    | _ => fail "br_on_null applies to references"
  | .brOnCast l r a =>
    let (c, t) ← value fuel ctx a none
    let (d, _) ← labelIdx ctx l
    let tgt ← resolveRef r
    match t with
    | .ref src =>
      return (c ++ [.brOnCast (← idx d) src tgt], .ref ⟨src.nullable && !tgt.nullable, src.heap⟩)
    | _ => fail "br_on_cast applies to references"
  | .brOnCastFail l r a =>
    let (c, t) ← value fuel ctx a none
    let (d, _) ← labelIdx ctx l
    let tgt ← resolveRef r
    match t with
    | .ref src =>
      return (c ++ [.brOnCastFail (← idx d) src tgt], .ref ⟨src.nullable && tgt.nullable, tgt.heap⟩)
    | _ => fail "br_on_cast_fail applies to references"
  -- Delegate only forms that `stmt` handles without sending the same node back.
  | .call (.get _) _ | .tailCall .. | .nop | .unreachable | .set .. | .structSet ..
  | .arraySet .. | .br .. | .brIf .. | .brTable .. | .brOnNonNull .. | .return_ ..
  | .sequence .. | .block .. | .loop .. | .while_ .. | .if_ .. =>
    let (c, ts, poly) ← stmt fuel ctx e (exp.map ([·]))
    match ts with
    | [t] => return (c, t)
    | _ =>
      if e matches .sequence _ then
        fail "unsupported: a multi-value operand is outside the Wax Core Fragment"
      if poly then
        match exp with
        | some t => return (c, t)
        | none => fail "cannot infer the type of a diverging expression"
      else fail "this expression must produce exactly one value"
  | .call .. => fail "unsupported: calls through references (call_ref) are outside the fragment"
  | .let_ .. => fail "a let binding must occur in a statement list"

/-- `e as t_s/_u` that is not a packed read. -/
def castValue (fuel : Nat) (ctx : FCtx) (a : Instr) (dst : Wasm.ValType) (k : NumKind)
    (s : Signage) (strict : Bool) : M (Code × Wasm.ValType) := do
  match fuel with
  | 0 => fail "expression too deeply nested"
  | fuel + 1 =>
  if flexible a && (k == .f32 || k == .f64) then
    let (c, _) ← value fuel ctx a (some VT.i32)
    return (c ++ (← signedCastCode VT.i32 k s strict), dst)
  let (c, t) ← value fuel ctx a none
  match t with
  | .ref r =>
    if !(k == .i32 || k == .i64) then fail "invalid conversion of a reference"
    let pre : Code := if r.heap == .abstract .i31 then [] else [.refCast ⟨false, .abstract .i31⟩]
    let ext : Code := if k == .i64 then [.convert (.extend (sign s))] else []
    return (c ++ pre ++ [.i31Get (sign s)] ++ ext, dst)
  | _ => return (c ++ (← signedCastCode t k s strict), dst)

/-- Elaborate a function or method call: callee name, arguments, results. -/
def callCode (fuel : Nat) (ctx : FCtx) (f : Instr) (args : List Instr) :
    M (Code × Nat × List Wasm.ValType) := do
  match fuel with
  | 0 => fail "expression too deeply nested"
  | fuel + 1 =>
  match f with
  | .get x =>
    if (ctx.vars.lookup x).isSome then
      fail "unsupported: calls through references (call_ref) are outside the fragment"
    match lookupIdx (← read).funcs x with
    | some (i, ft) =>
      if args.length != ft.params.length then
        fail s!"function '{x}' expects {ft.params.length} argument(s)"
      let cs ← (args.zip ft.params).mapM fun (a, t) => do
        let (c, ta) ← value fuel ctx a (some t)
        expectSub ta t
        pure c
      return (cs.flatten, i, ft.results)
    | none => fail s!"unknown function '{x}'"
  | _ => fail "unsupported: calls through references (call_ref) are outside the fragment"

/-- A statement: its code, the types it leaves, and whether it ends unconditionally. -/
def stmt (fuel : Nat) (ctx : FCtx) (e : Instr) (exp : Option (List Wasm.ValType)) :
    M (Code × List Wasm.ValType × Bool) := do
  match fuel with
  | 0 => fail "statement too deeply nested"
  | fuel + 1 =>
  match e with
  | .nop => return ([.nop], [], false)
  | .unreachable => return ([.unreachable], [], true)
  | .set x op v =>
    let (isLocal, i, t, mutable) ← lookupVar ctx x
    if !mutable then fail s!"'{x}' is immutable"
    match op with
    | none =>
      let (c, tv) ← value fuel ctx v (some t)
      expectSub tv t
      return (c ++ [← setCode isLocal i], [], false)
    | some op => stmt fuel ctx (compoundExpansion x op v) exp
  | .structSet r f v =>
    let (cr, tr) ← value fuel ctx r none
    let (ti, names, fs) ← structInfo tr
    match names.findIdx? (· == f) with
    | some fi =>
      match fs[fi]? with
      | some ft =>
        if ft.mutability != .var then fail s!"field '{f}' is immutable"
        let (cv, _) ← value fuel ctx v (some ft.storage.unpacked)
        return (cr ++ cv ++ [.structSet (← idx ti) (← idx fi)], [], false)
      | none => fail s!"unknown field '{f}'"
    | none => fail s!"unknown field '{f}'"
  | .arraySet r i v =>
    let (cr, tr) ← value fuel ctx r none
    let (ti, ft) ← arrayInfo tr
    let (ci, _) ← value fuel ctx i (some VT.i32)
    let (cv, _) ← value fuel ctx v (some ft.storage.unpacked)
    return (cr ++ ci ++ cv ++ [.arraySet (← idx ti)], [], false)
  | .let_ _ _ => fail "internal: let outside a statement list"
  | .br l v =>
    let (d, ts) ← labelIdx ctx l
    let c ← match v, ts with
      | none, [] => pure []
      | some v, [t] => do pure (← value fuel ctx v (some t)).1
      | some v, _ => do pure (← stmt fuel ctx v (some ts)).1
      | none, _ => fail s!"branch to '{l}' must carry a value"
    return (c ++ [.br (← idx d)], [], true)
  | .brIf l c =>
    let (d, ts) ← labelIdx ctx l
    if !ts.isEmpty then fail "unsupported: br_if to a label carrying values"
    let (cc, _) ← value fuel ctx c (some VT.i32)
    return (cc ++ [.brIf (← idx d)], [], false)
  | .brTable ls dflt i =>
    let ds ← ls.mapM fun l => do idx (k := .label) (← labelIdx ctx l).1
    let (dd, _) ← labelIdx ctx dflt
    let (ci, _) ← value fuel ctx i (some VT.i32)
    return (ci ++ [.brTable ds (← idx dd)], [], true)
  | .brOnNonNull l a =>
    let (c, _) ← value fuel ctx a none
    let (d, _) ← labelIdx ctx l
    return (c ++ [.brOnNonNull (← idx d)], [], false)
  | .return_ v =>
    let c ← match v, ctx.results with
      | none, [] => pure []
      | some v, [t] => do pure (← value fuel ctx v (some t)).1
      | some v, ts => do pure (← stmt fuel ctx v (some ts)).1
      | none, _ => fail "return must carry the function's results"
    return (c ++ [.return_], [], true)
  | .tailCall f args =>
    let (c, i, _) ← callCode fuel ctx f args
    return (c ++ [.returnCall (← idx i)], [], true)
  | .call (.get f) args =>
    -- `callCode` decides: a defined function is called directly; a local callee (`call_ref`)
    -- is explicitly unsupported; any other name is unknown. (Handing the call to `value` here
    -- would come straight back to `stmt`, until the fuel ran out.)
    let (c, i, rs) ← callCode fuel ctx (.get f) args
    return (c ++ [.call (← idx i)], rs, false)
  | .sequence items =>
    let exps : List (Option Wasm.ValType) := match exp with
      | some ts => if ts.length == items.length then ts.map some else items.map fun _ => none
      | none => items.map fun _ => none
    let r ← (items.zip exps).mapM fun (it, x) => value fuel ctx it x
    return ((r.map (·.1)).flatten, r.map (·.2), false)
  | .block lbl bt body =>
    let (c, ts, poly) ← labelled fuel ctx lbl bt body exp false
    return ([.block (← blockTypeOf ts) c], ts, poly && false)
  | .loop lbl bt body =>
    match bt with
    | some ⟨[], rs⟩ =>
      let rs ← rs.mapM valType
      let (c, _, _) ← stmts fuel { ctx with labels := ⟨lbl, []⟩ :: ctx.labels } body (some rs)
      return ([.loop (← blockTypeOf rs) c], rs, false)
    | some _ => fail "unsupported: block parameters are outside the formalized fragment"
    | none =>
      let (c, ts, p) ← stmts fuel { ctx with labels := ⟨lbl, []⟩ :: ctx.labels } body exp
      let ts := if p then exp.getD ts else ts
      return ([.loop (← blockTypeOf ts) c], ts, false)
  | .while_ lbl cond step body =>
    stmt fuel ctx (lowerWhile lbl cond step body) exp
  | .if_ lbl bt cond thenB elseB =>
    let (cc, _) ← value fuel ctx cond (some VT.i32)
    let declared ← match bt with
      | some ⟨[], rs⟩ => some <$> rs.mapM valType
      | some _ => fail "unsupported: block parameters are outside the formalized fragment"
      | none => pure none
    let run (ts : List Wasm.ValType) : M (Code × Code × List Wasm.ValType × Bool × Bool) := do
      let ctx' := { ctx with labels := ⟨lbl, ts⟩ :: ctx.labels }
      let (ct, tt, pt) ← stmts fuel ctx' thenB (some ts)
      let (ce, te, pe) ← match elseB with
        | some b => stmts fuel ctx' b (some ts)
        | none => pure ([], [], false)
      let res := if pt then te else tt
      pure (ct, ce, res, pt, pe)
    let (ct, ce, ts) ← match declared with
      | some ts => do let (ct, ce, _, _, _) ← run ts; pure (ct, ce, ts)
      | none =>
        let saved ← get
        let first := exp.getD []
        let (ct, ce, res, pt, pe) ← run first
        if (pt && pe) || res == first then pure (ct, ce, first)
        else
          set saved
          let (ct, ce, _, _, _) ← run res
          pure (ct, ce, res)
    return (cc ++ [.if_ (← blockTypeOf ts) ct ce], ts, false)
  | _ =>
    let (c, t) ← value fuel ctx e (exp.bind fun ts => if ts.length == 1 then ts.head? else none)
    return (c, [t], false)

/-- A labelled `do` block: its body code and result types (inferred when not declared). -/
def labelled (fuel : Nat) (ctx : FCtx) (lbl : Option String) (bt : Option BlockType)
    (body : List Instr) (exp : Option (List Wasm.ValType)) (_loop : Bool) :
    M (Code × List Wasm.ValType × Bool) := do
  match fuel with
  | 0 => fail "statement too deeply nested"
  | fuel + 1 =>
  match bt with
  | some ⟨[], rs⟩ =>
    let rs ← rs.mapM valType
    let (c, _, p) ← stmts fuel { ctx with labels := ⟨lbl, rs⟩ :: ctx.labels } body (some rs)
    return (c, rs, p)
  | some _ => fail "unsupported: block parameters are outside the formalized fragment"
  | none =>
    let saved ← get
    let first := exp.getD []
    let (c, ts, p) ← stmts fuel { ctx with labels := ⟨lbl, first⟩ :: ctx.labels } body exp
    if p || ts == first then return (c, first, p)
    set saved
    let (c, _, p) ← stmts fuel { ctx with labels := ⟨lbl, ts⟩ :: ctx.labels } body (some ts)
    return (c, ts, p)

/-- A statement list, with `let` scoping and the expected leftover types `exp`. -/
def stmts (fuel : Nat) (ctx : FCtx) (es : List Instr) (exp : Option (List Wasm.ValType)) :
    M (Code × List Wasm.ValType × Bool) := do
  match fuel with
  | 0 => fail "block too long"
  | fuel + 1 =>
  match es with
  | [] => return ([], [], false)
  | .let_ pats init :: rest =>
    let anns ← pats.mapM fun (_, t) => t.mapM valType
    let (code, ctx') ← match pats, init with
      | [(x, ann)], some v =>
        -- The local is allocated before its initializer is elaborated (upstream order).
        let slot ← match x with
          | some _ => some <$> allocLocal VT.i32
          | none => pure none
        let (c, t) ← value fuel ctx v (← ann.mapM valType)
        let t ← match ← ann.mapM valType with
          | some a => do expectSub t a; pure a
          | none => pure t
        match x, slot with
        | some x, some i =>
          let st ← get
          set { st with locals := st.locals.set! (i - st.numParams) t }
          pure (c ++ [.localSet (← idx i)], { ctx with vars := (x, i, t) :: ctx.vars })
        | _, _ => pure (c ++ [.drop], ctx)
      | _, some v =>
        let expTs := if anns.all Option.isSome then some (anns.filterMap id) else none
        let (c, ts, _) ← match v with
          | .sequence items =>
            if items.length == anns.length then do
              let r ← (items.zip anns).mapM fun (it, a) => value fuel ctx it a
              pure ((r.map (·.1)).flatten, r.map (·.2), false)
            else stmt fuel ctx v expTs
          | _ => stmt fuel ctx v expTs
        if ts.length != pats.length then
          fail s!"this let binds {pats.length} names but the value has {ts.length}"
        let tys := (ts.zip anns).map fun (t, a) => a.getD t
        -- Locals are allocated and set right to left (the last value is on top).
        let mut code := c
        let mut vars := ctx.vars
        let mut bound : List (String × Nat × Wasm.ValType) := []
        for ((x, _), t) in (pats.zip tys).reverse do
          match x with
          | some x =>
            let i ← allocLocal t
            code := code ++ [.localSet (← idx i)]
            bound := (x, i, t) :: bound
          | none => code := code ++ [.drop]
        vars := bound.reverse ++ vars
        pure (code, { ctx with vars := vars })
      | _, none =>
        let mut vars := ctx.vars
        for ((x, _), a) in pats.zip anns do
          match x, a with
          | some x, some t =>
            let i ← allocLocal t
            vars := (x, i, t) :: vars
          | _, none => fail "a let without initializer needs a type"
          | none, some _ => pure ()
        pure ([], { ctx with vars := vars })
    let (c, ts, p) ← stmts fuel ctx' rest exp
    return (code ++ c, ts, p)
  | [e] =>
    match exp with
    | some ts@(_ :: _ :: _) =>
      if flexible e then stmt fuel ctx e ((ts.getLast?).map ([·])) else stmt fuel ctx e exp
    | _ => stmt fuel ctx e exp
  | e :: rest =>
    -- With several expected results, the trailing statements produce them in order.
    let multi := match exp with | some (_ :: _ :: _) => true | _ => false
    let expE : Option (List Wasm.ValType) := match exp with
      | some ts@(_ :: _ :: _) =>
        if rest.length < ts.length then (ts[ts.length - 1 - rest.length]?).map ([·]) else none
      | _ => none
    let (c, ts, p) ← stmt fuel ctx e (if multi then expE else none)
    let restExp := if multi then exp else exp.bind fun x => if ts.isEmpty then some x else none
    let (c', ts', p') ← stmts fuel ctx rest restExp
    return (c ++ c', (if p' then ts' else ts ++ ts'), p || p')

end

/-! ## Modules -/

def exportNames (name : String) (attrs : List Attribute) : M (List String) := do
  attrs.filterMapM fun a => do
    if a.name != "export" then return none
    match a.value with
    | none => return some name
    | some (.string none b) =>
      match String.fromUTF8? ⟨b.toArray⟩ with
      | some s => return some s
      | none => fail "an export name must be valid UTF-8"
    | some _ => fail "#[export = …] expects a string"

def importName (name : String) (attrs : List Attribute) : M String := do
  match attrs.find? (·.name == "import") with
  | some ⟨_, some (.string none b)⟩ =>
    match String.fromUTF8? ⟨b.toArray⟩ with
    | some s => return s
    | none => fail "an import name must be valid UTF-8"
  | some _ => fail "#[import = …] expects a string"
  | none => return name

def checkAttrs (attrs : List Attribute) (allowed : List String) : M Unit := do
  for a in attrs do
    unless allowed.contains a.name do
      fail s!"unsupported attribute '#[{a.name}]'"

/-- The signature of a function declaration: explicit type, signature, or both. -/
def declSignature (ty : Option String) (sign : Option FuncType) : M (Nat × Wasm.FuncType) := do
  match ty, sign with
  | some x, _ =>
    let i ← namedType x
    match (← entry i).sub.body with
    | .func ft =>
      if let some s := sign then
        let ft' ← funcType s
        if ft' != ft then fail s!"the signature does not match type '{x}'"
      return (i, ft)
    | _ => fail s!"'{x}' is not a function type"
  | none, some s =>
    let ft ← funcType s
    return (← typeUse ft, ft)
  | none, none => fail "a function needs a signature"

/-- `Typing.reserved_type_names` of Wax `v0.3.0`. -/
def reservedTypeNames : List String :=
  ["i32", "i64", "f32", "f64", "v128", "i8", "i16", "i32_s", "i32_u", "i32_s_strict",
   "i32_u_strict", "i64_s", "i64_u", "i64_s_strict", "i64_u_strict", "f32_s", "f32_u", "f64_s",
   "f64_u", "any", "array", "eq", "exn", "extern", "func", "i31", "nocont", "noexn", "noextern",
   "nofunc", "none", "struct", "atomic"]

/-- Explicit type definitions of a module, in order. -/
def collectTypes (m : Module) : Except String (Array TypeEntry × List (String × ValType)) := do
  let aliases := m.filterMap fun
    | .typeAlias n t => some (n, t)
    | _ => none
  let groups := m.filterMap fun
    | .types g => some g
    | _ => none
  let typeNames := groups.flatten.map (·.name)
  let aliasNames := aliases.map (·.1)
  for n in typeNames ++ aliasNames do
    if reservedTypeNames.contains n then
      throw s!"'{n}' is a reserved built-in type name."
  checkTypeNames typeNames aliasNames
  let names : Array (String × Unit) := (typeNames.map fun n => (n, ())).toArray
  let env0 : Env := { aliases := aliases, types := names.map fun (n, _) =>
    { name := n, sub := ⟨true, [], .struct []⟩, groupSize := 0, fieldNames := [] } }
  let mut out : Array TypeEntry := #[]
  for g in groups do
    for d in g do
      let r : M TypeEntry := do
        let comp ← compType d.comp
        let supers ← match d.supertype with
          | some s => do pure [← idx (k := .type_) (← namedType s)]
          | none => pure []
        let fieldNames := match d.comp with
          | .struct fs => fs.map (·.1)
          | _ => []
        return { name := d.name, sub := ⟨d.final, supers, comp⟩, groupSize := g.length,
                 fieldNames := fieldNames }
      let (e, _) ← (r.run env0).run {}
      out := out.push e
  for e in out do
    for s in e.sub.supertypes do
      match out[s.toNat]? with
      | some sup =>
        if sup.sub.final_ then
          throw s!"The type '{sup.name}' is final and cannot be extended; declare it 'open'."
      | none => pure ()
  return (out, aliases)
where
  /-- Types and value-type aliases share one namespace, and each name is bound once
  (`add_alias`/`add_type` of Wax `v0.3.0`). Upstream registers the aliases first, in source order,
  then the types; the loops below keep that order:
  * an alias whose name any type of the module bears is reported as a type, even when the alias
    comes first; a repeated alias as an alias;
  * a type (in any `rec` group, or earlier in the same one) named like an earlier type.

  `collectTypes` runs this after its reserved-name sweep, which checks every type name and then
  every alias name before any duplicate. So for a module with both a reserved name and a repeated
  name, which diagnostic comes first is not guaranteed to match upstream's alias-first phases
  (upstream checks each name for both, alias by alias, then type by type). Only the verdict is the
  same. Functions and globals are another namespace. It is a `where` helper of `collectTypes`
  rather than a `private` definition because `collectTypes` is exposed. -/
  checkTypeNames (typeNames aliasNames : List String) : Except String Unit := do
    let types : Std.HashSet String := Std.HashSet.ofList typeNames
    let mut seenAliases : Std.HashSet String := {}
    for n in aliasNames do
      if types.contains n then throw s!"A type named '{n}' is already bound."
      if seenAliases.contains n then throw s!"A type alias named '{n}' is already bound."
      seenAliases := seenAliases.insert n
    let mut seenTypes : Std.HashSet String := {}
    for n in typeNames do
      if seenTypes.contains n then throw s!"A type named '{n}' is already bound."
      seenTypes := seenTypes.insert n

/-- The recursion groups of the explicit types. -/
def explicitRecTypes (m : Module) (types : Array TypeEntry) : List Wasm.RecType := Id.run do
  let mut out : List Wasm.RecType := []
  let mut i := 0
  for f in m do
    match f with
    | .types g =>
      out := out ++ [⟨(types.toList.drop i |>.take g.length).map (·.sub)⟩]
      i := i + g.length
    | _ => pure ()
  return out

/-- Flattened imports in source order. -/
def importDecls (m : Module) : List (String × ImportDecl) :=
  m.flatMap fun
    | .import_ mn d => [(mn, d)]
    | .importGroup mn ds => ds.map (mn, ·)
    | _ => []

end Elab

open Elab in
/-- Elaboration of a module (sugar is also handled directly, by the same rewrites). -/
def lowerCore (m : Module) : Except String Wasm.Module := do
  let (types, aliases) ← collectTypes m
  let env0 : Env := { types := types, aliases := aliases }
  let prog : M Wasm.Module := do
    -- Index spaces: imports first.
    let imps := importDecls m
    let mut funcs : Array (String × Wasm.FuncType) := #[]
    let mut globals : Array (String × Wasm.GlobalType) := #[]
    let mut imports : List Wasm.Import := []
    for (mn, d) in imps do
      checkAttrs d.attributes ["import", "export"]
      let nm ← importName d.name d.attributes
      match d.kind with
      | .func ty sign =>
        let (ti, ft) ← declSignature ty sign
        funcs := funcs.push (d.name, ft)
        imports := imports ++ [⟨mn, nm, .func (← idx ti)⟩]
      | .global mutable t =>
        let gt : Wasm.GlobalType := ⟨if mutable then .var else .const, ← valType t⟩
        globals := globals.push (d.name, gt)
        imports := imports ++ [⟨mn, nm, .global gt⟩]
    -- Definitions: signatures and global types.
    let mut sigs : List (Nat × Wasm.FuncType) := []
    for f in m do
      match f with
      | .func name ty sign _ _ attrs =>
        checkAttrs attrs ["export", "start"]
        let (ti, ft) ← declSignature ty sign
        sigs := sigs ++ [(ti, ft)]
        funcs := funcs.push (name, ft)
      | _ => pure ()
    -- Globals, in order (an initializer sees earlier globals).
    let mut defGlobals : List Wasm.Global := []
    for f in m do
      match f with
      | .global name mutable ty init attrs =>
        checkAttrs attrs ["export"]
        let exp ← ty.mapM valType
        let (code, t) ← withReader (fun e => { e with funcs := funcs, globals := globals })
          (value (instrFuel init) {} init exp)
        let t ← match exp with
          | some a => do expectSub t a; pure a
          | none => pure t
        let gt : Wasm.GlobalType := ⟨if mutable then .var else .const, t⟩
        globals := globals.push (name, gt)
        defGlobals := defGlobals ++ [⟨gt, code⟩]
      | _ => pure ()
    -- Function bodies.
    let mut defFuncs : List Wasm.Func := []
    let mut fi := 0
    for f in m do
      match f with
      | .func _ _ sign lbl body _ =>
        let (ti, ft) := sigs.getD fi (0, ⟨[], []⟩)
        fi := fi + 1
        let names : List (Option String) := match sign with
          | some s => s.params.map (·.1)
          | none => ft.params.map fun _ => none
        let vars : List (String × Nat × Wasm.ValType) :=
          ((names.zip ft.params).zipIdx.filterMap fun (p, i) =>
            p.1.map fun n => (n, i, p.2)).reverse
        let st ← get
        set { st with locals := #[], numParams := ft.params.length }
        let ctx : FCtx := { vars := vars, labels := [⟨lbl, ft.results⟩], results := ft.results }
        let (code, ts, poly) ← withReader (fun e => { e with funcs := funcs, globals := globals })
          (stmts (bodyFuel body) ctx body (some ft.results))
        if !poly then
          if ts.length != ft.results.length then
            fail s!"the function body leaves {ts.length} value(s) but {ft.results.length} are expected"
          for (a, b) in ts.zip ft.results do
            withReader (fun e => { e with funcs := funcs, globals := globals }) (expectSub a b)
        let locals := (← get).locals.toList
        defFuncs := defFuncs ++ [⟨← idx ti, locals, code⟩]
      | _ => pure ()
    -- Exports, in source order; start function.
    let numImportedFuncs := imps.countP fun (_, d) => d.kind matches .func _ _
    let numImportedGlobals := imps.length - numImportedFuncs
    let mut exports : List Wasm.Export := []
    let mut start : Option FuncIdx := none
    let mut fIdx := numImportedFuncs
    let mut gIdx := numImportedGlobals
    let mut ifIdx := 0
    let mut igIdx := 0
    for f in m do
      match f with
      | .func name _ _ _ _ attrs =>
        for n in ← exportNames name attrs do
          exports := exports ++ [⟨n, .func (← idx fIdx)⟩]
        if attrs.any (·.name == "start") then
          if start.isSome then fail "a module may have at most one start function"
          start := some (← idx fIdx)
        fIdx := fIdx + 1
      | .global name _ _ _ attrs =>
        for n in ← exportNames name attrs do
          exports := exports ++ [⟨n, .global (← idx gIdx)⟩]
        gIdx := gIdx + 1
      | .import_ _ d | .importGroup _ [d] =>
        let isF := d.kind matches .func _ _
        let target : Wasm.ExternIdx ← if isF then .func <$> idx ifIdx else .global <$> idx igIdx
        for n in ← exportNames d.name d.attributes do
          exports := exports ++ [⟨n, target⟩]
        if isF then ifIdx := ifIdx + 1 else igIdx := igIdx + 1
      | .importGroup _ ds =>
        for d in ds do
          let isF := d.kind matches .func _ _
          let target : Wasm.ExternIdx ← if isF then .func <$> idx ifIdx else .global <$> idx igIdx
          for n in ← exportNames d.name d.attributes do
            exports := exports ++ [⟨n, target⟩]
          if isF then ifIdx := ifIdx + 1 else igIdx := igIdx + 1
      | _ => pure ()
    let implicitTypes := (← get).implicitTypes.toList.map fun ft =>
      (⟨[⟨true, [], .func ft⟩]⟩ : Wasm.RecType)
    return { types := explicitRecTypes m types ++ implicitTypes, imports := imports,
             globals := defGlobals, funcs := defFuncs, exports := exports, start := start }
  let (w, _) ← (prog.run env0).run {}
  return w

/-- **Lowering**: desugar (`desugarModule`), then elaborate to a Core 3.0 module. -/
def lower (m : Module) : Except String Wasm.Module :=
  lowerCore (desugarModule m)

end Silmaril.Wasm.Wax
