module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs

@[expose] public section

/-! # Wasm → Wax: conversion to the full Wax AST (slice 1)

`decompile : Wasm.Module → Except DecompileError (Full.Module Loc)` converts a valid module
into the full Wax abstract syntax (`Silmaril.Wasm.Wax.Full.Syntax`). `decompileBytes` does the
same for bytes, through the certified input stage (`Decompile.Input`).

## Pipeline

1. **Input.** `Input.ofModule`/`Input.ofBytes`: decode with the certified decoder, then validate.
   Invalid modules are rejected.
2. **Expression recovery.** `Stack.foldModule?`: function bodies as forests of trees, holes for
   operands that are not contiguous on the stack (`Fold`, exact: `flatten ∘ fold = id`).
3. **Conversion.** Each tree becomes a Wax expression, each top-level tree a statement. A hole
   is Wax `_`.

## Exactness policy

The conversion is designed so that recompiling its output gives back the same `Wasm.Module`,
not just an equivalent one. It therefore never relies on a peephole fusion or rewrite.

* **Spellings shared by distinct instruction sequences.** Upstream Wax
  (`docs/src/correspondence/round_trip.md`) lists spellings that compilers fuse or fold:
  - a literal under `-`, `as` or a method folds into a constant;
  - `m.load32(p) as i64_s/u` becomes a single packed load;
  - `(x as i32) as i64_s` becomes `i64.extend32_s`.

  This conversion never puts a literal, conversion or `load32` directly under such an operator.
  The operand becomes its own statement, and the operator reads it through a hole
  (`1.5; -_`).
* **Operands that have no syntactic position.** Examples are a `br_if` value carried to its
  label, or an `if` with parameters. These operands are emitted as earlier statements and
  read through holes. Evaluation order is unchanged, because only a prefix of each node's
  operands is moved out, and those are already evaluated first.
* **Literals.** A literal is ascribed its type whenever that type is not the literal's
  default: `i64` and `f32` always (`(5 : i64)`). A negative integer is `-n`, which compiles
  to one constant. Floats are written in exact hexadecimal, with `inf` and `nan:0x…` for
  their payloads.
* **Names.** Names are generated from indices, in disjoint shapes:
  - types `t_i`, functions `f_i`, memories `m_i`, globals `g_i`, locals and parameters `x_i`;
  - labels `l_d`, where `d` is the nesting depth.

  None of these shapes is a keyword or a built-in type name. The `name` section is not
  used yet.
* **Locals** are declared up front, one `let x_i: t;` each, in index order.
* **Fields.** The order is types, imports, memories, globals and functions. Each part
  keeps its index order. Exports are attributes, so their order in the export section is
  this field order. A module whose export section is in a different order is
  out of domain (`exportOrder`).

## Domain of slice 1

The following are converted:

- Types: function types, one per recursion group, final, with no supertypes.
- Imports and exports of functions and globals.
- Defined plain memories with their limits and exports, or a single unexported plain
  memory import and no defined memories.
- Globals.
- Functions.
- The start function.
- Instructions:
  - numeric scalar instructions;
  - locals and globals;
  - `memory.size`, `memory.grow`, `memory.fill` and `memory.copy` on these memories;
  - full-width scalar and packed integer loads and stores on these memories;
  - `drop`, `nop`, `unreachable`, and untyped `select`;
  - `block`, `loop` and `if`, with an empty or single-value block type;
  - `br`, `br_if`, `br_table` and `return`, carrying at most one value;
  - `call`.

Everything else is rejected with `outOfDomain`. This covers other memory import layouts, other memory
instructions, tables, data, element segments, tags, GC types and instructions, references, SIMD, exceptions, typed `select`,
and block types with parameters. Later slices extend the domain.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Convert

open Silmaril.Wasm.Wax.Full.Decompile.Fold

/-- Why decompilation failed. -/
inductive DecompileError where
  /-- The input was rejected (`Input.InputError`). -/
  | input (e : Input.InputError)
  /-- The module is valid, but uses something outside the decompiler's current domain. -/
  | outOfDomain (what : String)
  deriving Repr

/-- The decompiler's monad. -/
abbrev M := Except DecompileError

def unsupported {α : Type} (what : String) : M α := throw (.outOfDomain what)

/-! ## Syntax helpers -/

/-- The location of generated syntax (there is no source). -/
def noLoc : Loc := Loc.dummy

def L {α : Type} (a : α) : Located α := Located.noLoc a
def ident (s : String) : Ident := L s
def mk (d : InstrDesc Loc) : Instr Loc := Instr.noLoc d
def hole : Instr Loc := mk .hole

/-- A method call `recv.name(args)`. -/
def method (name : String) (recv : Instr Loc) (args : List (Instr Loc)) : Instr Loc :=
  mk (.call (mk (.structGet recv (ident name))) args)

/-! ## Names -/

def typeName (i : Nat) : String := s!"t_{i}"
def funcName (i : Nat) : String := s!"f_{i}"
def globalName (i : Nat) : String := s!"g_{i}"
def memName (i : Nat) : String := s!"m_{i}"
def localName (i : Nat) : String := s!"x_{i}"
def labelName (d : Nat) : String := s!"l_{d}"

/-! ## Types -/

def numType : Wasm.NumType → ValType
  | .int .i32 => .i32
  | .int .i64 => .i64
  | .float .f32 => .f32
  | .float .f64 => .f64

/-- Value types of slice 1: the numeric types. -/
def valType : Wasm.ValType → M ValType
  | .num t => pure (numType t)
  | .vec _ => unsupported "vector types"
  | .ref _ => unsupported "reference types"

/-- A function type with parameters named by `names` (unnamed when `none`). -/
def funcType (ft : Wasm.FuncType) (names : Option (List String) := none) : M FuncType := do
  let ps ← ft.params.mapM valType
  let named := match names with
    | some ns => ps.zipIdx.map fun (t, i) => L (some (ident (ns.getD i (localName i))), t)
    | none => ps.map fun t => L (none, t)
  pure ⟨named, ← ft.results.mapM valType⟩

/-! ## Literals -/

/-- `n` as `width` hexadecimal digits. -/
def hexDigits (width n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- The exact hexadecimal spelling of the magnitude of a float with `e` exponent bits, `m`
mantissa bits and bias `2^(e-1) - 1`, from its bits without the sign. -/
def floatMagnitude (e m : Nat) (bits : Nat) : String :=
  let exp := bits / 2 ^ m % 2 ^ e
  let man := bits % 2 ^ m
  let digits := (m + 3) / 4
  let frac := hexDigits digits (man * 2 ^ (4 * digits - m))
  let bias : Int := 2 ^ (e - 1) - 1
  let pexp (k : Int) : String := if k < 0 then s!"p{k}" else s!"p+{k}"
  if exp == 2 ^ e - 1 then
    if man == 0 then "inf" else s!"nan:0x{String.ofList (Nat.toDigits 16 man)}"
  else if exp == 0 then
    if man == 0 then "0x0p+0" else s!"0x0.{frac}{pexp (1 - bias)}"
  else s!"0x1.{frac}{pexp ((exp : Int) - bias)}"

/-- An integer literal of type `t` with bits `b`: non-negative decimal, or `-n`. -/
def intLit (t : Wasm.IntType) (b : BitVec t.width) : Instr Loc :=
  let v := b.toInt
  let lit := if v < 0 then mk (.unOp (L .neg) (mk (.int (toString (-v).toNat))))
    else mk (.int (toString v.toNat))
  match t with
  | .i32 => lit
  | .i64 => mk (.cast lit (.ascribed .i64))

/-- A float literal of type `t` with bits `b`. -/
def floatLit (t : Wasm.FloatType) (b : BitVec t.width) : Instr Loc :=
  let (e, m) : Nat × Nat := match t with | .f32 => (8, 23) | .f64 => (11, 52)
  let sign := b.toNat / 2 ^ (e + m) % 2 == 1
  let mag := mk (.float (floatMagnitude e m (b.toNat % 2 ^ (e + m))))
  let lit := if sign then mk (.unOp (L .neg) mag) else mag
  match t with
  | .f32 => mk (.cast lit (.ascribed .f32))
  | .f64 => lit

/-- Operands that a compiler may fold with an enclosing operator (see the module doc). -/
def foldable : Instr Loc → Bool
  | .mk (.int _) _ _ | .mk (.float _) _ _ => true
  | .mk (.unOp _ _) _ _ | .mk (.cast _ _) _ _ => true
  | .mk (.call (.mk (.structGet _ name) _ _) (_ :: _)) _ _ => name.desc == "load32"
  | _ => false

/-! ## Instructions -/

def signage : Wasm.Signedness → Signage
  | .signed => .signed
  | .unsigned => .unsigned

def intBinOp : Wasm.IntBinOp → Option BinOp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .div s => some (.div (some (signage s))) | .rem s => some (.rem (signage s))
  | .and => some .and | .or => some .or | .xor => some .xor | .shl => some .shl
  | .shr s => some (.shr (signage s))
  | .rotl | .rotr => none

def intRelOp : Wasm.IntRelOp → BinOp
  | .eq => .eq | .ne => .ne
  | .lt s => .lt (some (signage s)) | .gt s => .gt (some (signage s))
  | .le s => .le (some (signage s)) | .ge s => .ge (some (signage s))

def floatRelOp : Wasm.FloatRelOp → BinOp
  | .eq => .eq | .ne => .ne | .lt => .lt none | .gt => .gt none | .le => .le none
  | .ge => .ge none

def intNumType : Wasm.IntType → NumType
  | .i32 => .i32 | .i64 => .i64

def floatNumType : Wasm.FloatType → NumType
  | .f32 => .f32 | .f64 => .f64

/-- The cast target of a numeric conversion (`as …`), or a method name. -/
def convert : Wasm.ConvertOp → CastType ⊕ String
  | .wrap => .inl (.valtype .i32)
  | .extend s => .inl (.signedtype .i64 (signage s) false)
  | .trunc _ t s => .inl (.signedtype (intNumType t) (signage s) true)
  | .truncSat _ t s => .inl (.signedtype (intNumType t) (signage s) false)
  | .convert _ t s => .inl (.signedtype (floatNumType t) (signage s) false)
  | .demote => .inl (.valtype .f32)
  | .promote => .inl (.valtype .f64)
  | .reinterpretInt _ => .inr "to_bits"
  | .reinterpretFloat _ => .inr "from_bits"

/-- The conversion context: the nesting depth (number of enclosing labels, the function
body's included) and the label depths branched to so far. -/
structure Ctx where
  depth : Nat
  deriving Inhabited

/-- The absolute depth of relative label `l` at depth `d`, if it exists. -/
def labelAt (d : Nat) (l : Wasm.LabelIdx) : M Nat :=
  if l.toNat < d then pure (d - 1 - l.toNat) else unsupported "label out of range"

/-- Converted code: the statements to emit before an expression, and its label uses. -/
structure Out where
  pre : List (Instr Loc) := []
  used : List Nat := []

/-- How many of an instruction's operands (the last ones) may be written explicitly. -/
def capacity : Wasm.Instr → Nat → Nat
  | .block _ _, _ | .loop _ _, _ => 0
  | .if_ _ _ _, _ => 1
  | _, n => n

/-- The function type at type index `x` of the type definitions `tys`. -/
def funcTypeAt (tys : List Wasm.SubType) (x : Nat) : Option Wasm.FuncType :=
  match tys[x]? with
  | some ⟨_, _, .func ft⟩ => some ft
  | _ => none

/-- A block type as a Wax function type. A type index is reproduced by the compiler only
when the block type cannot be written in the short forms (no parameters, at most one
result) and it is the first final function type without supertypes that has these
parameters and results (the type the compiler looks up); other type indices are out of
domain. -/
def blockType (tys : List Wasm.SubType) : Wasm.BlockType → M FuncType
  | .empty => pure ⟨[], []⟩
  | .value t => do pure ⟨[], [← valType t]⟩
  | .typeIdx x => do
    let some ft := funcTypeAt tys x.toNat | unsupported "block type index"
    if ft.params.isEmpty && ft.results.length ≤ 1 then
      unsupported "block type index with a short form"
    let first := tys.findIdx? fun s => s.final_ && s.supertypes.isEmpty && s.body == .func ft
    unless first == some x.toNat do unsupported "block type index not the first matching type"
    funcType ft

/-- The label of a structured instruction at depth `d`, if it is branched to. -/
def labelIf (used : List Nat) (d : Nat) : Option Label :=
  if used.contains d then some (ident (labelName d)) else none

/-- Operators that may fold with their operand. -/
def needsUnfoldable : Wasm.Instr → Bool
  | .floatUnOp _ _ | .intUnOp _ _ | .convert _ => true
  | _ => false

/-- A block, loop or `if` whose type has parameters. -/
def hasParams : Instr Loc → Bool
  | .mk (.block _ ty _) _ _ | .mk (.loop _ ty _) _ _ | .mk (.if_ _ ty _ _ _) _ _ =>
    !ty.params.isEmpty
  | _ => false

/-- A converted tree: statements to emit first, the expression, and the label depths it
branches to. -/
abbrev Conv := List (Instr Loc) × Instr Loc × List Nat

/-- Memory accesses take labelled integer literals after their stack operands.
Core stores an alignment exponent, while Wax takes bytes. The offset is unsigned. -/
def memoryAccess (name : String) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (ops : List (Instr Loc)) : Instr Loc :=
  let label (key : String) (n : Nat) := mk (.labelled (ident key) (mk (.int (toString n))))
  method name (mk (.get (ident (memName x.toNat))))
    (ops ++ [label "offset" a.offset.val, label "align" (2 ^ a.align.val)])

/-- A full-width scalar access. -/
def scalarCall (store : Bool) (t : Wasm.NumType) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (ops : List (Instr Loc)) : Instr Loc :=
  let suffix := match t with
    | .int .i32 => "32" | .int .i64 => "64"
    | .float .f32 => "f32" | .float .f64 => "f64"
  memoryAccess ((if store then "store" else "load") ++ suffix) x a ops

/-- The cast selects a single packed load. As a cast it is already `foldable`,
so `assemble` separates it from an enclosing conversion. -/
def packedLoad (t : Wasm.IntType) (w : Wasm.PackSize) (s : Wasm.Signedness)
    (x : Wasm.MemIdx) (a : Wasm.MemArg) (p : Instr Loc) : Instr Loc :=
  mk (.cast (memoryAccess s!"load{w.width}" x a [p]) (.signedtype (intNumType t) (signage s) false))

/-- The stored value selects the opcode. An ascription emits no instruction and
gives even a polymorphic stack hole the required width (otherwise it defaults to i32). -/
def packedStore (t : Wasm.IntType) (w : Wasm.PackSize) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (p v : Instr Loc) : Instr Loc :=
  memoryAccess s!"store{w.width}" x a [p, mk (.cast v (.ascribed (numType (.int t))))]

/-- Alignment is bounded by the packed width, strictly below the integer width. -/
def packedArgOk (t : Wasm.IntType) (w : Wasm.PackSize) (a : Wasm.MemArg) : Bool :=
  decide (w.width < t.width ∧ a.align.val ≤ Nat.log2 (w.width / 8))

/-- Check the shape and bound the exponent even for direct calls to `node`.
The module input stage checks the index, address type and offset range. -/
def scalarNode (store : Bool) (t : Wasm.NumType) (x : Wasm.MemIdx) (a : Wasm.MemArg)
    (ops : List (Instr Loc)) (bs : List (List (Instr Loc) × List Nat)) :
    M (Instr Loc × List Nat) :=
  if ops.length = (if store then 2 else 1) ∧ bs.isEmpty ∧ a.align.val ≤ Nat.log2 (t.width / 8)
  then pure (scalarCall store t x a ops, [])
  else unsupported "malformed scalar memory access"

/-- The expression of instruction `h` at depth `d` with operands `ops` (holes first) and
converted bodies `bs` (statements and label uses of each). -/
def node (tys : List Wasm.SubType) (d : Nat) (h : Wasm.Instr) (ops : List (Instr Loc))
    (bs : List (List (Instr Loc) × List Nat)) : M (Instr Loc × List Nat) := do
  let op (i : Nat) : Instr Loc := ops.getD i hole
  let last : Instr Loc := ops.getLastD hole
  let body (i : Nat) : List (Instr Loc) × List Nat := bs.getD i ([], [])
  -- the operands of a branch: one expression, or a tuple `(e₁, …)` of several
  let packed : Option (Instr Loc) := match ops with
    | [] => none
    | [o] => some o
    | os => some (mk (.sequence os))
  match h with
  | .nop => pure (mk .nop, [])
  | .unreachable => pure (mk .unreachable, [])
  | .drop => pure (mk (.let_ [(none, none)] (some (op 0))), [])
  | .select none => pure (mk (.select (op 2) (op 0) (op 1)), [])
  | .select (some _) => unsupported "typed select"
  | .localGet x => pure (mk (.get (ident (localName x.toNat))), [])
  | .localSet x => pure (mk (.set (ident (localName x.toNat)) none (op 0)), [])
  | .localTee x => pure (mk (.tee (ident (localName x.toNat)) (op 0)), [])
  | .globalGet x => pure (mk (.get (ident (globalName x.toNat))), [])
  | .globalSet x => pure (mk (.set (ident (globalName x.toNat)) none (op 0)), [])
  -- Validation checks the index and address width. Defined memories start at zero,
  -- or the sole memory is imported as m_0.
  | .intLoad t none x a => scalarNode false (.int t) x a ops bs
  | .intLoad t (some (w, s)) x a =>
    match ops, bs with
    | [p], [] =>
      if packedArgOk t w a then pure (packedLoad t w s x a p, [])
      else unsupported "invalid packed memory argument"
    | _, _ => unsupported "malformed packed load node"
  | .floatLoad t x a => scalarNode false (.float t) x a ops bs
  | .intStore t none x a => scalarNode true (.int t) x a ops bs
  | .intStore t (some w) x a =>
    match ops, bs with
    | [p, v], [] =>
      if packedArgOk t w a then pure (packedStore t w x a p v, [])
      else unsupported "invalid packed memory argument"
    | _, _ => unsupported "malformed packed store node"
  | .floatStore t x a => scalarNode true (.float t) x a ops bs
  | .memorySize x =>
    match ops, bs with
    | [], [] => pure (method "size" (mk (.get (ident (memName x.toNat)))) [], [])
    | _, _ => unsupported "malformed memory.size node"
  | .memoryGrow x =>
    match ops, bs with
    | [delta], [] => pure (method "grow" (mk (.get (ident (memName x.toNat)))) [delta], [])
    | _, _ => unsupported "malformed memory.grow node"
  | .memoryFill x =>
    match ops, bs with
    | [_, _, _], [] => pure (method "fill" (mk (.get (ident (memName x.toNat)))) ops, [])
    | _, _ => unsupported "malformed memory.fill node"
  | .memoryCopy dst src =>
    match ops, bs with
    | [_, _, _], [] =>
      let recv := mk (.get (ident (memName dst.toNat)))
      if dst = src then pure (method "copy" recv ops, [])
      else pure (method "copy" recv (mk (.get (ident (memName src.toNat))) :: ops), [])
    | _, _ => unsupported "malformed memory.copy node"
  | .call f => pure (mk (.call (mk (.get (ident (funcName f.toNat)))) ops), [])
  | .intConst t b => pure (intLit t b, [])
  | .floatConst t b => pure (floatLit t b, [])
  | .intBinOp _ o =>
    match intBinOp o with
    | some b => pure (mk (.binOp (L b) (op 0) (op 1)), [])
    | none => pure (method (if o == .rotl then "rotl" else "rotr") (op 0) [op 1], [])
  | .intRelOp _ o => pure (mk (.binOp (L (intRelOp o)) (op 0) (op 1)), [])
  | .intTestOp _ .eqz => pure (mk (.unOp (L .not) (op 0)), [])
  | .intUnOp _ (.extend .i32) =>
    -- `i64.extend32_s` has no method; its only spelling is `(x as i32) as i64_s`, which
    -- compilers lower to the single instruction (`round_trip.md`, "Shared spellings").
    pure (mk (.cast (mk (.cast (op 0) (.valtype .i32))) (.signedtype .i64 .signed false)), [])
  | .intUnOp _ o =>
    let name := match o with
      | .clz => "clz" | .ctz => "ctz" | .popcnt => "popcnt"
      | .extend .i8 => "extend8_s" | .extend .i16 => "extend16_s"
      | .extend .i32 => "extend32_s" | .extend .i64 => "extend64_s"
    pure (method name (op 0) [], [])
  | .floatUnOp _ .neg => pure (mk (.unOp (L .neg) (op 0)), [])
  | .floatUnOp _ o =>
    let name := match o with
      | .abs => "abs" | .sqrt => "sqrt" | .ceil => "ceil" | .floor => "floor"
      | .trunc => "trunc" | .nearest => "nearest" | .neg => "neg"
    pure (method name (op 0) [], [])
  | .floatBinOp _ o =>
    match o with
    | .add => pure (mk (.binOp (L .add) (op 0) (op 1)), [])
    | .sub => pure (mk (.binOp (L .sub) (op 0) (op 1)), [])
    | .mul => pure (mk (.binOp (L .mul) (op 0) (op 1)), [])
    | .div => pure (mk (.binOp (L (.div none)) (op 0) (op 1)), [])
    | .min => pure (method "min" (op 0) [op 1], [])
    | .max => pure (method "max" (op 0) [op 1], [])
    | .copysign => pure (method "copysign" (op 0) [op 1], [])
  | .floatRelOp _ o => pure (mk (.binOp (L (floatRelOp o)) (op 0) (op 1)), [])
  | .convert c =>
    match convert c with
    | .inl t => pure (mk (.cast (op 0) t), [])
    | .inr m => pure (method m (op 0) [], [])
  | .return_ => pure (mk (.return_ packed), [])
  | .br l => do
    let a ← labelAt d l
    pure (mk (.br (ident (labelName a)) packed), [a])
  | .brIf l => do
    let a ← labelAt d l
    pure (mk (.brIf (ident (labelName a)) (packed.getD hole)), [a])
  | .brTable ls l => do
    let as ← (ls ++ [l]).mapM (labelAt d)
    pure (mk (.brTable (as.map (ident ∘ labelName)) (packed.getD hole)), as)
  | .block bt _ => do
    let ty ← blockType tys bt
    let (b, used) := body 0
    pure (mk (.block (labelIf used d) ty (L b)), used.filter (· != d))
  | .loop bt _ => do
    let ty ← blockType tys bt
    let (b, used) := body 0
    pure (mk (.loop (labelIf used d) ty (L b)), used.filter (· != d))
  | .if_ bt _ _ => do
    let ty ← blockType tys bt
    let (t, u₁) := body 0
    let (e, u₂) := body 1
    let used := u₁ ++ u₂
    let elseBlock := if e.isEmpty then none else some (L e)
    pure (mk (.if_ (labelIf used d) ty last (L t) elseBlock), used.filter (· != d))
  | _ => unsupported "instruction outside slice 1"

/-- Assemble a node from its converted arguments `cs` (see the module doc): the last
`capacity` operands stay explicit, but none before an argument that needs statements of
its own, and none under an operator with a folding hazard; the others become statements
read back through holes. -/
def assemble (tys : List Wasm.SubType) (d : Nat) (h : Wasm.Instr) (k : Nat) (cs : List Conv)
    (bs : List (List (Instr Loc) × List Nat)) : M Conv := do
  let n := k + cs.length
  let cap := capacity h n
  let forced := cs.length - min cs.length cap
  let lastPre := ((cs.zipIdx.filter fun ((p, _, _), _) => !p.isEmpty).getLast?.map (·.2)).getD 0
  -- a block with parameters draws them from the stack, so it must stay a statement
  let lastBlock := ((cs.zipIdx.filter fun ((_, e, _), _) => hasParams e).getLast?.map
    (·.2 + 1)).getD 0
  let cut := max forced (max lastPre lastBlock)
  let hazard := needsUnfoldable h && (cs.drop cut).any fun (_, e, _) => foldable e
  let cut := if hazard then cs.length else cut
  let before := cs.take cut
  let kept := cs.drop cut
  let pre := before.flatMap (fun (p, e, _) => p ++ [e]) ++ ((kept.head?.map (·.1)).getD [])
  let ops := List.replicate (k + before.length) hole ++ kept.map (·.2.1)
  let (e, u) ← node tys d h ops bs
  pure (pre, e, cs.flatMap (·.2.2) ++ u ++ bs.flatMap (·.2))

mutual
/-- Convert a tree at depth `d`. -/
def term (tys : List Wasm.SubType) (d : Nat) : Term → M Conv
  | .node h k args bodies => do
    let cs ← terms tys d args
    let bs ← forests tys (d + 1) bodies
    assemble tys d h k cs bs

/-- Convert trees at depth `d`. -/
def terms (tys : List Wasm.SubType) (d : Nat) : List Term → M (List Conv)
  | [] => pure []
  | t :: ts => do
    let c ← term tys d t
    let cs ← terms tys d ts
    pure (c :: cs)

/-- Convert bodies (each a forest) at depth `d`: their statements and label uses. -/
def forests (tys : List Wasm.SubType) (d : Nat) : List (List Term) → M (List (List (Instr Loc) × List Nat))
  | [] => pure []
  | b :: bs => do
    let cs ← terms tys d b
    let rest ← forests tys d bs
    pure ((cs.flatMap (fun (p, e, _) => p ++ [e]), cs.flatMap (·.2.2)) :: rest)
end

/-- A forest as statements at depth `d`, with its label uses. -/
def forest (tys : List Wasm.SubType) (d : Nat) (ts : List Term) : M (List (Instr Loc) × List Nat) := do
  let cs ← terms tys d ts
  pure (cs.flatMap (fun (p, e, _) => p ++ [e]), cs.flatMap (·.2.2))

/-! ## Module -/

/-- The function types of slice 1: one per group, final, without supertypes. -/
def typeField (i : Nat) : Wasm.RecType → M (Located (ModuleField Loc))
  | ⟨[⟨true, [], .func ft⟩]⟩ => do
    let f ← funcType ft
    pure (L (.type_ [L (ident (typeName i),
      { typ := .func f, supertype := none, final := true, descriptor := none,
        describes := none })]))
  | _ => unsupported "types other than final function types without supertypes"

def stringAttr (name : String) (value : String) : Attribute :=
  { name, value := some (mk (.string none value.toUTF8.toList)), guard := none, span := noLoc }

def flagAttr (name : String) : Attribute :=
  { name, value := none, guard := none, span := noLoc }

/-- Export attributes of the entity `x`, in export-section order. -/
def exportAttrs (m : Wasm.Module) (x : Wasm.ExternIdx) : List Attribute :=
  (m.exports.filter fun e => e.index == x).map fun e => stringAttr "export" e.name

def startAttrs (m : Wasm.Module) (f : Nat) : List Attribute :=
  if m.start.map (·.toNat) == some f then [flagAttr "start"] else []

/-- The function type of type index `x`. -/
def funcTypeOf (m : Wasm.Module) (x : Wasm.TypeIdx) : M Wasm.FuncType :=
  match m.typeDefinitions[x.toNat]? with
  | some ⟨_, _, .func ft⟩ => pure ft
  | _ => unsupported "function type index"

/-- `n` as a 32-bit index (indices of a decoded module are below `2^32`). -/
def idx (n : Nat) : Fin (2 ^ 32) := ⟨n % 2 ^ 32, Nat.mod_lt _ (by decide)⟩

/-- Imported memory types in Core index order. -/
def memoryImports (m : Wasm.Module) : List Wasm.MemoryType :=
  m.imports.filterMap fun im => match im.type with | .memory mt => some mt | _ => none

def importField (m : Wasm.Module) (counts : Nat × Nat) (im : Wasm.Import) :
    M (Located (ModuleField Loc) × (Nat × Nat)) := do
  let (nf, ng) := counts
  let nameAttr := stringAttr "import" im.name
  match im.type with
  | .func t =>
    let _ ← funcTypeOf m t
    let decl : ImportDecl := ⟨ident (funcName nf),
      .func (some (ident (typeName t.toNat))) none false,
      nameAttr :: exportAttrs m (.func ⟨idx nf⟩)⟩
    pure (L (.import_ (L im.moduleName.toUTF8.toList) (L decl)), (nf + 1, ng))
  | .global gt =>
    let decl : ImportDecl := ⟨ident (globalName ng),
      .global (gt.mutability == .var) (← valType gt.value),
      nameAttr :: exportAttrs m (.global ⟨idx ng⟩)⟩
    pure (L (.import_ (L im.moduleName.toUTF8.toList) (L decl)), (nf, ng + 1))
  | .memory mt =>
    -- No offset for memField or loweredExports. With no definitions, the export-order
    -- check already rules out memory exports. Keep both other index spaces unchanged.
    if (memoryImports m).length = 1 ∧ m.memories = [] then
      let decl : ImportDecl := ⟨ident (memName 0),
        .memory (match mt.address with | .i32 => .i32 | .i64 => .i64)
          (some (UInt64.ofNat mt.limits.min.val, mt.limits.max.map fun x => UInt64.ofNat x.val))
          none false, [nameAttr]⟩
      pure (L (.import_ (L im.moduleName.toUTF8.toList) (L decl)), (nf, ng))
    else unsupported "an imported memory must be the only memory"
  | _ => unsupported "imports other than functions, globals and memories"

/-- A literal without its ascription: in a typed global initializer the declared type fixes
the literal's type, and an ascription is not a constant expression. -/
def unascribe : Instr Loc → Instr Loc
  | .mk (.cast e (.ascribed _)) _ _ => e
  | e => e

/-- A constant expression (a global initializer) as one Wax expression. -/
def constExpr (e : Wasm.Expr) : M (Instr Loc) := do
  match e with
  | [.intConst t b] => pure (unascribe (intLit t b))
  | [.floatConst t b] => pure (unascribe (floatLit t b))
  | [.globalGet x] => pure (mk (.get (ident (globalName x.toNat))))
  | _ => unsupported "global initializer"

/-- A defined global, as the field of global index `i`. -/
def globalField (m : Wasm.Module) (i : Nat) (g : Wasm.Global) : M (Located (ModuleField Loc)) := do
  let t ← valType g.type.value
  let init ← constExpr g.init
  pure (L (.global (ident (globalName i)) (g.type.mutability == .var) (some t) init
    (exportAttrs m (.global ⟨idx i⟩))))

/-- A defined function, as the field of function index `i`, with its folded body. -/
def funcField (m : Wasm.Module) (i : Nat) (f : Wasm.Func) (body : List Term) :
    M (Located (ModuleField Loc)) := do
  let ft ← funcTypeOf m f.type
  let np := ft.params.length
  let sign ← funcType ft (some ((List.range np).map localName))
  let decls ← f.locals.zipIdx.mapM fun (t, j) => do
    pure (mk (.let_ [(some (ident (localName (np + j))), some (← valType t))] none))
  let (stmts, used) ← forest m.typeDefinitions 1 body
  let label := if used.contains 0 then some (ident (labelName 0)) else none
  pure (L (.func (ident (funcName i)) (some (ident (typeName f.type.toNat))) (some sign)
    (label, decls ++ stmts)
    (exportAttrs m (.func ⟨idx i⟩) ++ startAttrs m i)))

/-- A defined memory as a field, with its export attributes. Core memories are plain: they
carry an address type and limits only, so the field has no page size, no `shared` flag and no
data. The limits are below `2 ^ 64` (`Fin (2 ^ 64)`), so `UInt64.ofNat` is exact. -/
def memField (m : Wasm.Module) (i : Nat) (mt : Wasm.MemoryType) : Located (ModuleField Loc) :=
  L (.memory (ident (memName i))
    (match mt.address with | .i32 => .i32 | .i64 => .i64)
    (some (UInt64.ofNat mt.limits.min.val, mt.limits.max.map fun x => UInt64.ofNat x.val))
    none false [] (exportAttrs m (.memory ⟨idx i⟩)))

/-- The export section a field list lowers to: each field's export attributes, in field
order. -/
def loweredExports (m : Wasm.Module) (nfi ngi : Nat) : List Wasm.Export :=
  let importTargets := (m.imports.foldl (fun (acc : List Wasm.ExternIdx × Nat × Nat) im =>
    let (xs, nf, ng) := acc
    match im.type with
    | .func _ => (xs ++ [.func ⟨idx nf⟩], nf + 1, ng)
    | .global _ => (xs ++ [.global ⟨idx ng⟩], nf, ng + 1)
    | _ => (xs, nf, ng)) ([], 0, 0)).1
  let memTargets := (List.range m.memories.length).map fun i => Wasm.ExternIdx.memory ⟨idx i⟩
  let globalTargets := (List.range m.globals.length).map fun i => Wasm.ExternIdx.global ⟨idx (ngi + i)⟩
  let funcTargets := (List.range m.funcs.length).map fun i => Wasm.ExternIdx.func ⟨idx (nfi + i)⟩
  (importTargets ++ memTargets ++ globalTargets ++ funcTargets).flatMap fun x =>
    m.exports.filter fun e => e.index == x

/-- **Decompile** a valid module to the full Wax AST. -/
def decompile (m : Wasm.Module) : M (Module Loc) := do
  match Input.ofModule m with
  | .error e => throw (.input e)
  | .ok _ => pure ()
  let some bodies := Stack.foldModule? m
    | unsupported "expression recovery failed (not expected on a valid module)"
  let nfi := m.importedFunctions.length
  let ngi := (m.imports.filter fun im => match im.type with | .global _ => true | _ => false).length
  unless (loweredExports m nfi ngi).map (fun e => (e.name, e.index)) ==
      m.exports.map (fun e => (e.name, e.index)) do
    unsupported "export order not reproducible by field order"
  if let some s := m.start then
    if s.toNat < nfi then unsupported "start function is an import"
  let types ← m.types.zipIdx.mapM fun (r, i) => typeField i r
  let (imports, _) ← m.imports.foldlM (fun (acc : List (Located (ModuleField Loc)) × Nat × Nat) im => do
    let (fs, c) := acc
    let (f, c') ← importField m c im
    pure (fs ++ [f], c')) ([], 0, 0)
  let globals ← m.globals.zipIdx.mapM fun (g, i) => globalField m (ngi + i) g
  let funcs ← (m.funcs.zip bodies).zipIdx.mapM fun ((f, b), i) => funcField m (nfi + i) f b
  unless m.tables.isEmpty && m.data.isEmpty && m.elems.isEmpty && m.tags.isEmpty do
    unsupported "tables, data, element segments or tags"
  let mems := m.memories.zipIdx.map fun (mt, i) => memField m i mt
  pure (types ++ imports ++ mems ++ globals ++ funcs)

/-- **Decompile bytes**: certified decoding and validation (`Input.ofBytes`), then
`decompile`. -/
def decompileBytes (b : ByteArray) : M (Module Loc) :=
  match Input.ofBytes b with
  | .error e => throw (.input e)
  | .ok v => decompile v.module

end Silmaril.Wasm.Wax.Full.Decompile.Convert
