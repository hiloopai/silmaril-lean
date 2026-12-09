module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Atomics.Defs

@[expose] public section

/-! # The memory lane: memory, table, segment, atomic and SIMD memory operations

The memory lane of the typer (`Elab.Env`, "Lanes"). It follows `src/lib-wax/typing.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

| Surface form | Upstream | Here |
| --- | --- | --- |
| `m.load32(p, offset: 4, align: 2)`, `m.store8(p, v)`, … | `type_mem_method_call` | `elabScalar` |
| `m.atomic_load16(p)`, `m.atomic_rmw_cmpxchg8(p, e, r)`, `m.atomic_wait32(p, e, t)`, … | `type_atomic_method_call` | `elabAtomic` |
| `m.loadv128(p)`, `m.load8x8_s(p)`, `m.load32_splat(p)`, `m.store16_lane(p, v, lane: 7)`, … | `type_simd_mem_method_call` | `elabSimd` |
| `m.size()`, `m.grow(n)`, `m.fill(d, v, n)`, `m.copy([src,] d, s, n)`, `m.init(seg, d, s, n)` | `type_mem_mgmt_call` | `elabMemMgmt` |
| `t.size()`, `t.grow(v, n)`, `t.fill(d, v, n)`, `t.copy([src,] d, s, n)`, `t.init(seg, d, s, n)` | `type_table_mgmt_call` | `elabTableMgmt` |
| `t[i]`, `t[i] = v` | `ArrayGet`/`ArraySet` arms of `type_aggregate_access` | `elab?` |
| `seg.drop()` | the `drop` arm of `call_instruction` | `elab?` |
| `atomic::fence()` | the `atomic` arm of `type_path_intrinsic_call` | `elab?` |

The method tables (`Scalar`, `Family`, `SimdMem`) transcribe `mem_load_result`,
`mem_store_method`, `mem_natural_align`, `src/lib-wasm/atomics.ml` (`family`,
`method_name`, `family_bytes`) and `src/lib-wasm/simd.ml` (`mem_method`).

## Receivers and shared spellings

A method applies to a memory (table, segment) only when its receiver is a bare name of
one, not shadowed by a local (`memory_receiver`, `table_receiver`, `segment_receiver`).
The receiver is a static immediate, not a stack operand. The forms are tried in
upstream's `call_instruction` order: atomic, scalar, SIMD, memory management, table
management, `drop`. A form that does not apply returns `none` so that the dispatcher
passes the instruction on. This is how the spellings shared with other lanes stay
apart:
* `fill`/`copy`/`init` on an array reference, and `x[i]` on an array, are the gc lane's;
* `s.f(…)` on a struct with a function field is the calls lane's;
* a narrow load under `as iN_s`/`as iN_u` is typed by `elabCast?` (the conversion lane
  leaves `i8`/`i16` operands to this lane) and fused by `Lower.Memory.lowerCast?`.

## Immediates

Stack operands are positional; the immediates `offset`, `align` and (for lane
accesses) `lane` are labelled integer literals (`take_labels`). They are checked as
upstream's `check_memarg` does: an offset fits `u64`, and is below `2³²` on a 32-bit
memory; an alignment is a power of two at most `16` and at most the natural
alignment. An atomic access requires its natural alignment exactly. The lane is below
`16 / natural`. The pre-0.3 positional immediates are rejected, as upstream does with
a migration message.

## Differences from upstream

* The first error aborts (`ElabM`), as in the other lanes; upstream recovers and
  reports all errors, accepting and rejecting the same bodies.
* Table element compatibility (`check_elem_subtype`, and an element value against a
  table's reference type) uses the dispatcher's shared reference relation
  (`Hooks.refs.sub`, the gc lane's) when it answers, then `Env.refSub` if set.
  Without it, only equal heap types (by name) and nullability widening are decided;
  other reference subtyping is reported, never accepted silently.

## Module environment and the lane

`Env` lists the memories, tables and segments in scope; `Env.ofModule` reads them from
`ModuleEnv`, which the module lane fills from the fields and imports. `lane` is the
`ElabLane` the registry wires in.

## Typed tree

A receiver or segment operand is a static node that records the name's kind:
`.path ⟨"<memory>", _⟩ m` (also `<table>`, `<data>`, `<elem>`). The marker starts with
`<`, so no source path has it. The lowering reads the kind from it and needs no module
environment.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Memory

open Target (VecLoadOp LaneWidth AtomicRmwOp IntKind)

/-! ## The module tables this lane reads -/

/-- `ctx.memories`, `ctx.tables`, `ctx.datas` and `ctx.elems`. -/
structure Env where
  memories : List (String × AddrType) := []
  tables : List (String × AddrType × RefType) := []
  datas : List String := []
  elems : List (String × RefType) := []
  /-- Reference subtyping (`val_subtype` on references), when the gc lane provides it
  (`Elab.GC`'s `TypeTable.refSub`). Without it, this lane decides only equal heap
  types and nullability widening. -/
  refSub : Option (RefType → RefType → Bool) := none
  /-- The shared reference operations of the dispatcher (`Hooks.refs`, the gc lane's
  subtyping once it is wired). Consulted first; `none` from it falls back to `refSub`
  and then to equal heap types with nullability widening. -/
  refs : RefOps := {}

/-- The tables of the module environment (`ModuleEnv`, filled by the module lane). -/
def Env.ofModule (m : ModuleEnv) : Env where
  memories := m.memories.map fun (x, at_, _, _) => (x, at_)
  tables := m.tables
  datas := m.datas
  elems := m.elems

/-! ## Method tables -/

/-- The scalar access methods (`mem_load_result`, `mem_store_method`). -/
inductive Scalar where
  | load8 | load16 | load32 | load64 | loadf32 | loadf64
  | store8 | store16 | store32 | store64 | storef32 | storef64
  deriving DecidableEq, Repr, Inhabited

namespace Scalar

def all : List Scalar :=
  [load8, load16, load32, load64, loadf32, loadf64,
   store8, store16, store32, store64, storef32, storef64]

def name : Scalar → String
  | load8 => "load8" | load16 => "load16" | load32 => "load32" | load64 => "load64"
  | loadf32 => "loadf32" | loadf64 => "loadf64"
  | store8 => "store8" | store16 => "store16" | store32 => "store32" | store64 => "store64"
  | storef32 => "storef32" | storef64 => "storef64"

def ofName? (s : String) : Option Scalar := all.find? (·.name == s)

def isStore : Scalar → Bool
  | store8 | store16 | store32 | store64 | storef32 | storef64 => true
  | _ => false

/-- A narrow store: its instruction depends on the value's width. -/
def isNarrowStore : Scalar → Bool
  | store8 | store16 | store32 => true
  | _ => false

/-- `mem_natural_align`, in bytes. -/
def natural : Scalar → Nat
  | load8 | store8 => 1
  | load16 | store16 => 2
  | load32 | store32 | loadf32 | storef32 => 4
  | load64 | store64 | loadf64 | storef64 => 8

/-- `mem_load_result`. A narrow load's signedness and width come from an enclosing
`as` cast; alone it is `i8`/`i16`. -/
def loadResult? : Scalar → Option InferredType
  | load8 => some .int8 | load16 => some .int16
  | load32 => some (.valtype i32) | load64 => some (.valtype i64)
  | loadf32 => some (.valtype f32) | loadf64 => some (.valtype f64)
  | _ => none

end Scalar

/-- `Atomics.width`: the access width named by an atomic method. -/
inductive AWidth where
  | w8 | w16 | w32 | w64
  deriving DecidableEq, Repr, Inhabited

def AWidth.all : List AWidth := [.w8, .w16, .w32, .w64]
def AWidth.name : AWidth → String | .w8 => "8" | .w16 => "16" | .w32 => "32" | .w64 => "64"
/-- `width_bytes`. -/
def AWidth.bytes : AWidth → Nat | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8

/-- `Atomics.family`: a method name fixes the access width; a store or
read-modify-write picks `i32` or `i64` by its value operand. -/
inductive Family where
  | load (w : AWidth)
  | store (w : AWidth)
  | rmw (op : AtomicRmwOp) (w : AWidth)
  | wait (t : IntKind)
  | notify
  deriving DecidableEq, Repr, Inhabited

namespace Family

/-- `families`, in upstream's completion order. -/
def all : List Family :=
  AWidth.all.map load ++ AWidth.all.map store ++
  (Target.Atomics.rmwOps.flatMap fun op => AWidth.all.map (rmw op)) ++
  [wait .i32, wait .i64, notify]

/-- `method_name`. -/
def methodName : Family → String
  | load w => "atomic_load" ++ w.name
  | store w => "atomic_store" ++ w.name
  | rmw op w => "atomic_rmw_" ++ Target.Atomics.rmwStr op ++ w.name
  | wait .i32 => "atomic_wait32"
  | wait .i64 => "atomic_wait64"
  | notify => "atomic_notify"

/-- `of_method_name`. -/
def ofMethodName? (s : String) : Option Family := all.find? (·.methodName == s)

/-- `family_bytes`: the access width in bytes, which is also the required alignment. -/
def bytes : Family → Nat
  | load w | store w | rmw _ w => w.bytes
  | wait .i32 => 4
  | wait .i64 => 8
  | notify => 4

/-- The number of value operands after the address. -/
def nValues : Family → Nat
  | load _ => 0
  | store _ | notify => 1
  | rmw .cmpxchg _ | wait _ => 2
  | rmw _ _ => 1

end Family

/-- The kind of a SIMD memory access (`Simd.mem_method`). -/
inductive SimdKind where
  | load (op : VecLoadOp)
  | store
  | splat (w : LaneWidth)
  | loadLane (w : LaneWidth)
  | storeLane (w : LaneWidth)
  deriving DecidableEq, Repr, Inhabited

namespace SimdKind

def laneBytes : LaneWidth → Nat | .i8 => 1 | .i16 => 2 | .i32 => 4 | .i64 => 8
def laneName : LaneWidth → String | .i8 => "8" | .i16 => "16" | .i32 => "32" | .i64 => "64"
def lanes : List LaneWidth := [.i8, .i16, .i32, .i64]

def loadName : VecLoadOp → String
  | .load128 => "loadv128" | .load8x8S => "load8x8_s" | .load8x8U => "load8x8_u"
  | .load16x4S => "load16x4_s" | .load16x4U => "load16x4_u"
  | .load32x2S => "load32x2_s" | .load32x2U => "load32x2_u"
  | .load32Zero => "load32_zero" | .load64Zero => "load64_zero"

def loads : List VecLoadOp :=
  [.load128, .load8x8S, .load8x8U, .load16x4S, .load16x4U, .load32x2S, .load32x2U,
   .load32Zero, .load64Zero]

def all : List SimdKind :=
  loads.map load ++ [store] ++ lanes.map splat ++ lanes.map loadLane ++ lanes.map storeLane

def name : SimdKind → String
  | load op => loadName op
  | store => "storev128"
  | splat w => "load" ++ laneName w ++ "_splat"
  | loadLane w => "load" ++ laneName w ++ "_lane"
  | storeLane w => "store" ++ laneName w ++ "_lane"

def ofName? (s : String) : Option SimdKind := all.find? (·.name == s)

/-- `m_nat_align`. -/
def natural : SimdKind → Nat
  | load .load128 => 16
  | load .load32Zero => 4
  | load _ => 8
  | store => 16
  | splat w | loadLane w | storeLane w => laneBytes w

/-- `m_lane`. -/
def hasLane : SimdKind → Bool
  | loadLane _ | storeLane _ => true
  | _ => false

/-- The stack operands after the address: a vector for stores and lane accesses. -/
def takesVector : SimdKind → Bool
  | store | loadLane _ | storeLane _ => true
  | _ => false

/-- `m_result`: whether a `v128` is produced. -/
def hasResult : SimdKind → Bool
  | load _ | splat _ | loadLane _ => true
  | store | storeLane _ => false

end SimdKind

/-- `is_mgmt_method`. -/
def isMgmt (s : String) : Bool := s == "size" || s == "grow" || s == "fill" || s == "copy" || s == "init"

/-! ## Literal immediates -/

/-- `int_literal`: the value of an integer literal's text if it fits `u64`. Hex
literals are read by `Int64.of_string` and decimal ones as `0u…`; both accept the
`_` separators the lexer allows. -/
def uint64? (s : String) : Option Nat :=
  let cs := s.toList.filter (· != '_')
  let v := match cs with
    | '0' :: 'x' :: r | '0' :: 'X' :: r => Literal.digits 16 r
    | r => Literal.digits 10 r
  v.bind fun n => if n < 2 ^ 64 then some n else none

/-- The value of an integer-literal instruction (`int_literal`). -/
def intLit? {ι : Type} (i : Instr ι) : Option Nat :=
  match i.desc with
  | .int s => uint64? s
  | _ => none

/-- The address type's value type (`address_cell`). -/
def addrType : AddrType → IValType | .i32 => i32 | .i64 => i64

/-! ## Receivers -/

def shadowed (x : Ident) : ElabM Bool := return ((← get).locals.lookup x.desc).isSome

/-- `memory_receiver`: the memory's address type. -/
def memory? (env : Env) (x : Ident) : ElabM (Option AddrType) := do
  if ← shadowed x then return none
  return env.memories.lookup x.desc

/-- `table_receiver`: the table's address and element types. -/
def table? (env : Env) (x : Ident) : ElabM (Option (AddrType × RefType)) := do
  if ← shadowed x then return none
  return env.tables.lookup x.desc

/-- `segment_receiver`. -/
def isSegment (env : Env) (x : Ident) : ElabM Bool := do
  if ← shadowed x then return false
  return env.datas.contains x.desc || (env.elems.lookup x.desc).isSome

/-- A bare name receiver `x` of `x.meth(…)`. -/
def receiver? {ι : Type} (i : Instr ι) : Option Ident :=
  match i.desc with
  | .get x => some x
  | _ => none

/-! ## Arguments -/

def mk (i : Instr Loc) (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr :=
  .mk d ⟨cells, i.info⟩ i.hints

/-- The kind of a static name: a memory, table, data or element segment. -/
inductive Static where
  | memory | table | data | elem
  deriving DecidableEq, Repr, Inhabited

/-- The marker namespace of a static name in the typed tree. It starts with `<`, so no
source path has it (as upstream's synthesized `<…>` type names). -/
def Static.marker : Static → String
  | .memory => "<memory>" | .table => "<table>" | .data => "<data>" | .elem => "<elem>"

def Static.ofMarker? : String → Option Static
  | "<memory>" => some .memory | "<table>" => some .table
  | "<data>" => some .data | "<elem>" => some .elem
  | _ => none

/-- A static-immediate node (receiver, segment name): no stack values. It records the
name's kind, decided here with local shadowing (`memory_receiver`, …), so the lowering
needs no module environment: `.path ⟨"<memory>", _⟩ m`. -/
def static (k : Static) (x : Ident) (loc : Loc) : TypedInstr :=
  .mk (.path ⟨k.marker, loc⟩ x) ⟨#[], loc⟩ {}

/-- The kind and name of a static node. -/
def static? {ι : Type} (i : Instr ι) : Option (Static × Ident) :=
  match i.desc with
  | .path k x => (Static.ofMarker? k.desc).map (·, x)
  | _ => none

/-- `split_labelled_args` with `take_labels`: the positional operands and the labelled
immediates. A positional argument after a label, an unknown or repeated label, and a
label whose payload is not an integer literal are errors. -/
def splitArgs (allowed : List String) (args : List (Instr Loc)) :
    ElabM (List (Instr Loc) × List (String × Instr Loc)) := do
  let mut pos := #[]
  let mut labels : Array (String × Instr Loc) := #[]
  for a in args do
    match a.desc with
    | .labelled l e =>
      unless allowed.contains l.desc do
        fail l.loc s!"unknown argument label `{l.desc}`; expected one of {allowed}"
      if (labels.toList.lookup l.desc).isSome then
        fail l.loc s!"duplicate argument label `{l.desc}`"
      unless (match e.desc with | .int _ => true | _ => false) do
        fail e.info "an integer literal is required"
      labels := labels.push (l.desc, e)
    | _ =>
      unless labels.isEmpty do fail a.info "a positional argument follows a labelled one"
      pos := pos.push a
  return (pos.toList, labels.toList)

/-- `mem_immediates`: exactly `nstack` stack operands. Extra integer literals are the
pre-0.3 positional immediates, reported with the labelled spelling. -/
def checkArity (loc : Loc) (example_ : String) (nstack : Nat) (pos : List (Instr Loc)) :
    ElabM Unit := do
  if pos.length < nstack then
    fail loc s!"expected {nstack} operands, got {pos.length}"
  let extra := pos.drop nstack
  if extra.isEmpty then return
  let migration := extra.length ≤ 3 &&
    extra.all fun a => match a.desc with | .int _ => true | _ => false
  if migration then
    fail ((extra.head?.map (·.info)).getD loc) s!"memory immediates are labelled: write `{example_}`"
  else fail loc s!"expected {nstack} operands, got {pos.length}"

/-- `check_memarg`. -/
def checkMemArg (at_ : AddrType) (natural : Nat) (align offset : Option (Instr Loc)) :
    ElabM Unit := do
  if let some o := offset then
    match intLit? o with
    | none => fail o.info "the memory offset does not fit 64 bits"
    | some v =>
      if at_ == .i32 && v ≥ 2 ^ 32 then
        fail o.info "the offset of a 32-bit memory must be below 2^32"
  if let some a := align then
    match intLit? a with
    | none => fail a.info "the alignment does not fit 64 bits"
    | some v =>
      if v > 16 || v > natural then
        fail a.info s!"the alignment must be at most the natural alignment {natural}"
      unless [1, 2, 4, 8, 16].contains v do
        fail a.info "the alignment must be a power of two"

/-- A labelled immediate typed as a literal (`mem_call_arguments`); it is a static
immediate, so it leaves no stack value. -/
def labelled (l : String) (e : Instr Loc) (recur : Instr Loc → ElabM TypedInstr) :
    ElabM TypedInstr := do
  let e' ← recur e
  return .mk (.labelled ⟨l, e.info⟩ e') ⟨#[], e.info⟩ {}

/-- Elaborate the stack operands and labelled immediates, in argument order. -/
def elabArgs (recur : Instr Loc → ElabM TypedInstr) (pos : List (Instr Loc))
    (labels : List (String × Instr Loc)) : ElabM (List TypedInstr × List TypedInstr) := do
  let pos' ← pos.mapM recur
  let labels' ← labels.mapM fun (l, e) => labelled l e recur
  return (pos', labels')

/-- The `x.meth` callee node, with static receiver. -/
def callee (k : Static) (f : Instr Loc) (x meth : Ident) : TypedInstr :=
  let recvLoc := match f.desc with
    | .structGet r _ => r.info
    | _ => x.loc
  .mk (.structGet (static k x recvLoc) meth) ⟨#[], f.info⟩ {}

/-- `check_type` against a value type. -/
def checkAt (a : TypedInstr) (t : IValType) : ElabM Unit := do
  check a.info.loc (← one a) t

/-! ## Scalar, atomic and SIMD accesses -/

/-- `type_mem_method_call`. -/
def elabScalar (recur : Instr Loc → ElabM TypedInstr) (i f : Instr Loc) (m meth : Ident)
    (at_ : AddrType) (s : Scalar) (args : List (Instr Loc)) : ElabM TypedInstr := do
  let (pos, labels) ← splitArgs ["offset", "align"] args
  let nstack := if s.isStore then 2 else 1
  checkArity i.info s!"{m.desc}.{meth.desc}(..., offset: 16, align: 1)" nstack pos
  let (pos', labels') ← elabArgs recur pos labels
  if let addr :: rest := pos' then
    checkAt addr (addrType at_)
    if s.isStore then
      if let v :: _ := rest then
        match s with
        | .store64 => checkAt v i64
        | .storef32 => checkAt v f32
        | .storef64 => checkAt v f64
        | _ =>
          -- A narrowing store wraps, so it accepts any integer, including a
          -- literal too large for `i32`.
          match ← getT (← one v) with
          | .valtype ⟨.i32, _⟩ | .valtype ⟨.i64, _⟩
          | .int | .number | .largeInt | .unknown | .error => pure ()
          | _ => fail v.info.loc "this expression must be an integer"
  checkMemArg at_ s.natural (labels.lookup "align") (labels.lookup "offset")
  let res ← match s.loadResult? with
    | some t => pure #[← fresh t]
    | none => pure #[]
  return mk i (.call (callee .memory f m meth) (pos' ++ labels')) res

/-- `type_atomic_method_call`. -/
def elabAtomic (recur : Instr Loc → ElabM TypedInstr) (i f : Instr Loc) (m meth : Ident)
    (at_ : AddrType) (fam : Family) (args : List (Instr Loc)) : ElabM TypedInstr := do
  let (pos, labels) ← splitArgs ["offset", "align"] args
  checkArity i.info s!"{m.desc}.{meth.desc}(..., offset: 16)" (1 + fam.nValues) pos
  let (pos', labels') ← elabArgs recur pos labels
  let rest ← match pos' with
    | addr :: rest => do checkAt addr (addrType at_); pure rest
    | [] => pure []
  -- A narrow value operand picks the i32/i64 family by its type. A hole is pinned to
  -- a flexible integer, so the operation it feeds can still be emitted.
  let checkValue (v : TypedInstr) : ElabM Cell := do
    let c ← one v
    match ← getT c with
    | .unknown => do setT c .int; pure c
    | .error => pure c
    | _ => do checkInt v.info.loc c (← fresh .int); pure c
  let res : Array Cell ← match fam with
    | .load .w8 => pure #[← fresh .int8]
    | .load .w16 => pure #[← fresh .int16]
    | .load .w32 => pure #[← fresh (.valtype i32)]
    | .load .w64 => pure #[← fresh (.valtype i64)]
    | .store .w64 => do rest.forM (checkAt · i64); pure #[]
    | .store _ => do rest.forM fun v => discard (checkValue v); pure #[]
    | .rmw op w => match rest with
      | [] => pure #[← fresh .error]
      | v :: more =>
        if w == .w64 then do rest.forM (checkAt · i64); pure #[← fresh (.valtype i64)]
        else do
          let vc ← checkValue v
          if let (.cmpxchg, r :: _) := (op, more) then
            let rc ← one r
            match ← getT vc, ← getT rc with
            | .unknown, _ | .error, _ | _, .unknown | _, .error => pure ()
            | _, _ => checkInt r.info.loc vc rc
          pure #[vc]
    | .wait t => do
      if let e :: more := rest then
        checkAt e (if t == .i32 then i32 else i64)
        more.forM (checkAt · i64)
      pure #[← fresh (.valtype i32)]
    | .notify => do rest.forM (checkAt · i32); pure #[← fresh (.valtype i32)]
  -- Only the offset is range-checked by `check_memarg`; the alignment must be exactly
  -- the access width.
  checkMemArg at_ fam.bytes none (labels.lookup "offset")
  if let some a := labels.lookup "align" then
    unless intLit? a == some fam.bytes do
      fail a.info s!"an atomic access requires its natural alignment {fam.bytes}"
  return mk i (.call (callee .memory f m meth) (pos' ++ labels')) res

/-- `type_simd_mem_method_call`. -/
def elabSimd (recur : Instr Loc → ElabM TypedInstr) (i f : Instr Loc) (m meth : Ident)
    (at_ : AddrType) (k : SimdKind) (args : List (Instr Loc)) : ElabM TypedInstr := do
  let allowed := if k.hasLane then ["lane", "offset", "align"] else ["offset", "align"]
  let (pos, labels) ← splitArgs allowed args
  let nstack := if k.takesVector then 2 else 1
  let ex := if k.hasLane then "(..., lane: 0, offset: 16)" else "(..., offset: 16)"
  checkArity i.info s!"{m.desc}.{meth.desc}{ex}" nstack pos
  let (pos', labels') ← elabArgs recur pos labels
  if let addr :: rest := pos' then
    checkAt addr (addrType at_)
    rest.forM (checkAt · ⟨.v128, none⟩)
  if k.hasLane then
    match labels.lookup "lane" with
    | none => fail meth.loc "a lane access needs a `lane:` immediate"
    | some l =>
      let maxLane := 16 / k.natural
      match intLit? l with
      | some v => unless v < maxLane do fail l.info s!"the lane index must be below {maxLane}"
      | none => fail l.info s!"the lane index must be below {maxLane}"
  checkMemArg at_ k.natural (labels.lookup "align") (labels.lookup "offset")
  let res ← if k.hasResult then pure #[← fresh (.valtype ⟨.v128, none⟩)] else pure #[]
  return mk i (.call (callee .memory f m meth) (pos' ++ labels')) res

/-! ## Bulk operations -/

/-- The narrower of two address types: a length indexes both memories (tables). -/
def minAddr : AddrType → AddrType → AddrType
  | .i64, .i64 => .i64
  | _, _ => .i32

/-- Heap types compared by name: a type index's source location does not count. -/
def sameHeap : HeapType → HeapType → Bool
  | .type_ a, .type_ b | .exact a, .exact b => a.desc == b.desc
  | a, b => a == b

/-- `check_elem_subtype` and an element value's check. With the gc lane's subtyping
(`Env.refSub`) it is decided there; otherwise only equal heap types and nullability
widening are decided, and anything else is reported as the gc lane's. -/
def refSub (env : Env) (loc : Loc) (src dst : RefType) : ElabM Unit := do
  let probe ← fresh (.valtype ⟨.ref src, none⟩)
  match ← env.refs.sub loc probe ⟨.ref dst, none⟩ with
  | some true => return
  | some false => fail loc "the reference type is not a subtype of the table's element type"
  | none => pure ()
  if let some sub := env.refSub then
    unless sub src dst do fail loc "the reference type is not a subtype of the table's element type"
    return
  if sameHeap src.typ dst.typ && (dst.nullable || !src.nullable) then return
  if sameHeap src.typ dst.typ then fail loc "a nullable reference where a non-nullable one is required"
  fail loc "reference subtyping between distinct heap types is not elaborated yet (gc lane)"

/-- A table element operand: settle it at the table's reference type. -/
def checkElem (env : Env) (v : TypedInstr) (rt : RefType) : ElabM Unit := do
  let c ← one v
  match ← getT c with
  | .valtype ⟨.ref r, _⟩ => refSub env v.info.loc r rt
  | .null | .unknownRef =>
    match ← env.refs.sub v.info.loc c ⟨.ref rt, none⟩ with
    | some true => pure ()
    | some false => fail v.info.loc "the reference type is not a subtype of the table's element type"
    | none => check v.info.loc c ⟨.ref rt, none⟩
  | _ => check v.info.loc c ⟨.ref rt, none⟩

/-- A 4-argument `copy`/`init` whose first argument names a memory, table or
segment: that name and the three operands. -/
def namedFirst? (args : List (Instr Loc)) : Option (Ident × Loc × List (Instr Loc)) :=
  match args with
  | [a, d, s, n] => (receiver? a).map fun x => (x, a.info, [d, s, n])
  | _ => none

/-- `type_mem_mgmt_call`. -/
def elabMemMgmt (env : Env) (recur : Instr Loc → ElabM TypedInstr) (i f : Instr Loc)
    (m meth : Ident) (at_ : AddrType) (args : List (Instr Loc)) : ElabM TypedInstr := do
  let addr := addrType at_
  let call (args' : List TypedInstr) (cells : Array Cell) : TypedInstr :=
    mk i (.call (callee .memory f m meth) args') cells
  match meth.desc, args with
  | "size", [] => return call [] #[← fresh (.valtype addr)]
  | "grow", [d] => do
    let d' ← recur d; checkAt d' addr
    return call [d'] #[← fresh (.valtype addr)]
  | "fill", [d, v, n] => do
    let d' ← recur d; let v' ← recur v; let n' ← recur n
    checkAt d' addr; checkAt v' i32; checkAt n' addr
    return call [d', v', n'] #[]
  | "copy", [d, s, n] => do
    let d' ← recur d; let s' ← recur s; let n' ← recur n
    checkAt d' addr; checkAt s' addr; checkAt n' addr
    return call [d', s', n'] #[]
  | "copy", args => do
    let some (src, sloc, rest) := namedFirst? args | fail i.info s!"invalid arguments to `{meth.desc}`"
    let some srcAt ← memory? env src | fail i.info s!"invalid arguments to `{meth.desc}`"
    let rest' ← rest.mapM recur
    if let [d', s', n'] := rest' then
      checkAt d' addr; checkAt s' (addrType srcAt); checkAt n' (addrType (minAddr at_ srcAt))
    return call (static .memory src sloc :: rest') #[]
  | "init", args => do
    let some (seg, sloc, rest) := namedFirst? args | fail i.info s!"invalid arguments to `{meth.desc}`"
    unless env.datas.contains seg.desc do fail seg.loc s!"unknown data segment `{seg.desc}`"
    let rest' ← rest.mapM recur
    if let [d', s', n'] := rest' then
      checkAt d' addr; checkAt s' i32; checkAt n' i32
    return call (static .data seg sloc :: rest') #[]
  | _, _ => fail i.info s!"invalid arguments to `{meth.desc}`"

/-- `type_table_mgmt_call`. -/
def elabTableMgmt (env : Env) (recur : Instr Loc → ElabM TypedInstr) (i f : Instr Loc)
    (t meth : Ident) (at_ : AddrType) (rt : RefType) (args : List (Instr Loc)) :
    ElabM TypedInstr := do
  let addr := addrType at_
  let call (args' : List TypedInstr) (cells : Array Cell) : TypedInstr :=
    mk i (.call (callee .table f t meth) args') cells
  match meth.desc, args with
  | "size", [] => return call [] #[← fresh (.valtype addr)]
  | "grow", [v, n] => do
    let v' ← recur v; let n' ← recur n
    checkElem env v' rt; checkAt n' addr
    return call [v', n'] #[← fresh (.valtype addr)]
  | "fill", [d, v, n] => do
    let d' ← recur d; let v' ← recur v; let n' ← recur n
    checkAt d' addr; checkElem env v' rt; checkAt n' addr
    return call [d', v', n'] #[]
  | "copy", [d, s, n] => do
    let d' ← recur d; let s' ← recur s; let n' ← recur n
    checkAt d' addr; checkAt s' addr; checkAt n' addr
    return call [d', s', n'] #[]
  | "copy", args => do
    let some (src, sloc, rest) := namedFirst? args | fail i.info s!"invalid arguments to `{meth.desc}`"
    let some (srcAt, srcRt) ← table? env src | fail i.info s!"invalid arguments to `{meth.desc}`"
    refSub env i.info srcRt rt
    let rest' ← rest.mapM recur
    if let [d', s', n'] := rest' then
      checkAt d' addr; checkAt s' (addrType srcAt); checkAt n' (addrType (minAddr at_ srcAt))
    return call (static .table src sloc :: rest') #[]
  | "init", args => do
    let some (seg, sloc, rest) := namedFirst? args | fail i.info s!"invalid arguments to `{meth.desc}`"
    let some segRt := env.elems.lookup seg.desc | fail seg.loc s!"unknown element segment `{seg.desc}`"
    refSub env i.info segRt rt
    let rest' ← rest.mapM recur
    if let [d', s', n'] := rest' then
      checkAt d' addr; checkAt s' i32; checkAt n' i32
    return call (static .elem seg sloc :: rest') #[]
  | _, _ => fail i.info s!"invalid arguments to `{meth.desc}`"

/-! ## The lane's entry point -/

/-- Elaborate `i` if it is a memory-lane form, else `none`. `recur` elaborates
operands with the full dispatcher. -/
def elab? (env : Env) (recur : Instr Loc → ElabM TypedInstr) (i : Instr Loc) :
    ElabM (Option TypedInstr) := do
  match i.desc with
  | .call f args =>
    match f.desc with
    | .structGet r meth =>
      let some x := receiver? r | return none
      if let some at_ ← memory? env x then
        if let some fam := Family.ofMethodName? meth.desc then
          return some (← elabAtomic recur i f x meth at_ fam args)
        if let some s := Scalar.ofName? meth.desc then
          return some (← elabScalar recur i f x meth at_ s args)
        if let some k := SimdKind.ofName? meth.desc then
          return some (← elabSimd recur i f x meth at_ k args)
        if isMgmt meth.desc then
          return some (← elabMemMgmt env recur i f x meth at_ args)
      if isMgmt meth.desc then
        if let some (at_, rt) ← table? env x then
          return some (← elabTableMgmt env recur i f x meth at_ rt args)
      if meth.desc == "drop" && args.isEmpty then
        if ← isSegment env x then
          let k : Static := if (env.elems.lookup x.desc).isSome then .elem else .data
          return some (mk i (.call (callee k f x meth) []) #[])
      return none
    | .path ns name =>
      if ns.desc == "atomic" && name.desc == "fence" then
        unless args.isEmpty do fail f.info "`atomic::fence` takes no operands"
        return some (mk i (.call (.mk (.path ns name) ⟨#[], f.info⟩ {}) []) #[])
      return none
    | _ => return none
  | .arrayGet r idx =>
    let some x := receiver? r | return none
    let some (at_, rt) ← table? env x | return none
    let idx' ← recur idx
    checkAt idx' (addrType at_)
    return some (mk i (.arrayGet (static .table x r.info) idx') #[← fresh (.valtype ⟨.ref rt, none⟩)])
  | .arraySet r idx v =>
    let some x := receiver? r | return none
    let some (at_, rt) ← table? env x | return none
    let idx' ← recur idx
    checkAt idx' (addrType at_)
    let v' ← recur v
    checkElem env v' rt
    return some (mk i (.arraySet (static .table x r.info) idx' v') #[])
  | _ => return none

/-! ## Hooks for the numeric lane's casts -/

/-- `atomic_narrow_load_width`: the width of an 8- or 16-bit atomic load, whose only
casts are the zero-extending `as i32_u`/`as i64_u`. -/
def atomicNarrowLoad? (env : Env) (i : Instr Loc) : ElabM (Option AWidth) := do
  match i.desc with
  | .call f _ => match f.desc with
    | .structGet r meth =>
      let some x := receiver? r | return none
      if (← memory? env x).isNone then return none
      match Family.ofMethodName? meth.desc with
      | some (.load .w8) => return some .w8
      | some (.load .w16) => return some .w16
      | _ => return none
    | _ => return none
  | _ => return none

/-- Whether `i` is a narrow (`i8`/`i16`) read of a memory: `m.load8/16(…)`, or
`m.atomic_load8/16(…)` (`some true`). -/
def narrowLoad? (env : Env) (i : Instr Loc) : ElabM (Option Bool) := do
  let .call f _ := i.desc | return none
  let .structGet r meth := f.desc | return none
  let some x := receiver? r | return none
  if (← memory? env x).isNone then return none
  if (← atomicNarrowLoad? env i).isSome then return some true
  match Scalar.ofName? meth.desc with
  | some .load8 | some .load16 => return some false
  | _ => return none

/-- The numeric lane's `as` on a narrow memory read (`signed_cast` on an `i8`/`i16`
operand, which `Elab.Conversion` leaves to this lane): only `as i32_s/u` and
`as i64_s/u` apply, and only the zero-extending ones to an atomic read. The result is
the target type. `none` when `i` is not such a cast; the conversion lane then handles
it. Packed struct and array reads are the gc lane's. -/
def elabCast? (env : Env) (recur : Instr Loc → ElabM TypedInstr) (i : Instr Loc) :
    ElabM (Option TypedInstr) := do
  let .cast inner target := i.desc | return none
  let some atomic ← narrowLoad? env inner | return none
  let t : IValType ← match target with
    | .signedtype .i32 _ _ => pure i32
    | .signedtype .i64 _ _ => pure i64
    | _ => fail i.info "a narrow memory read is converted with `as i32_s/u` or `as i64_s/u`"
  if let .signedtype _ .signed _ := target then
    if atomic then
      fail i.info "an atomic load zero-extends: use `as i32_u` or `as i64_u`"
  let inner' ← recur inner
  return some (mk i (.cast inner' target) #[← fresh (.valtype t)])

/-! ## The lane -/

/-- The memory lane (`Elab.Lane`): the memory-lane forms (`elab?`), then the casts of a
narrow memory read (`elabCast?`). Both decide from the instruction's shape and reads of
the environment and the scope before changing any state. Reference subtyping comes from
the dispatcher's shared `RefOps` (`Hooks.refs`). -/
def lane : ElabLane where
  name := "memory"
  run hooks i := do
    let env := { Env.ofModule (← read) with refs := hooks.refs }
    if let some r ← elab? env hooks.elabInstr i then return some r
    elabCast? env hooks.elabInstr i

end Silmaril.Wasm.Wax.Full.Elab.Memory
