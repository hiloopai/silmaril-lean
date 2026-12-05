module

public import Silmaril.Wasm.Wax.Full.Elab.Memory.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # Lowering the memory lane

`instruction` of `src/lib-conversion/to_wasm.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for the forms `Elab.Memory`
elaborates: the `Call (StructGet (Get m, meth), args)` arms on a memory, table or
segment receiver, `atomic::fence()`, `t[i]`/`t[i] = v` on a table, and the fused
narrow loads of the `Cast` arm (`lowerCast?`). As in `Lower.Body`, the output is the
text instance's flat instruction list: the stack operands in argument order, then the
instruction.

## Immediates

The pure maps from the method and its immediates to the target instruction are
separate definitions (`memArg`, `scalarInstr`, `atomicOp`, `simdInstr`); `Thms` proves
that each loses nothing.
* Memory, table and segment indices stay the symbolic names written in the source
  (`index`), never renumbered. A cross-memory `m.copy(src, d, s, n)` is
  `memory.copy m src`; `m.init(seg, d, s, n)` is `memory.init m seg` (destination,
  then source, in text order); likewise for tables.
* `align` defaults to the natural alignment of the access, `offset` to `0`
  (`memarg_of_labels`). A 64-bit offset is kept whole.
* A narrow store (`store8/16/32`) and a narrow atomic store or read-modify-write
  take the `i64` form when the value operand is an `i64`, else the `i32` form (also
  in dead code, where the value has no type), as upstream's `atomic_op` and store
  arms do.
* A narrow load alone is the zero-extending `i32` form. Its signed and `i64` forms
  come from an enclosing cast (`lowerCast?`); a double cast is left to the numeric
  lane's default cast, as upstream does.

## Interface

`lane` is the `LowerLane` the registry wires in. The lowering is generic in its monad
(`lower?`, `lowerCast?`), so it can also run outside `LowerM`. It needs no module
environment: elaboration records each receiver's and segment's kind in the typed tree
(`Elab.Memory.static`), with local shadowing already decided, and the lowering reads it.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Memory

open Target
open Elab.Memory (Scalar Family AWidth SimdKind Static static? intLit? isMgmt)

/-! ## Immediate maps -/

/-- `index`: a memory, table or segment name as a symbolic index. -/
def index (x : Ident) : TIdx := .id x.desc

/-- `memarg_of_labels`: `align` defaults to the natural alignment, `offset` to `0`. -/
def memArg (natural : Nat) (labels : List (String × Nat)) : MemArg :=
  ⟨(labels.lookup "offset").getD 0, (labels.lookup "align").getD natural⟩

/-- The scalar access of a method. `wide` is whether the stored value is an `i64`. -/
def scalarInstr (m : TIdx) (ma : MemArg) (wide : Bool) : Scalar → TInstr
  | .load8 => .loadS m ma .i32 .w8 .unsigned
  | .load16 => .loadS m ma .i32 .w16 .unsigned
  | .load32 => .load m ma .i32
  | .load64 => .load m ma .i64
  | .loadf32 => .load m ma .f32
  | .loadf64 => .load m ma .f64
  | .store8 => .storeS m ma (if wide then .i64 else .i32) .w8
  | .store16 => .storeS m ma (if wide then .i64 else .i32) .w16
  | .store32 => if wide then .storeS m ma .i64 .w32 else .store m ma .i32
  | .store64 => .store m ma .i64
  | .storef32 => .store m ma .f32
  | .storef64 => .store m ma .f64

/-- `atomic_op`: the concrete operation of a method family. `wide` is whether the value
operand is an `i64`. -/
def atomicOp (wide : Bool) : Family → AtomicOp
  | .notify => .notify
  | .wait t => .wait t
  | .load .w8 => .load .i32 (some .w8)
  | .load .w16 => .load .i32 (some .w16)
  | .load .w32 => .load .i32 none
  | .load .w64 => .load .i64 none
  | .store w => let (t, pw) := narrow w; .store t pw
  | .rmw op w => let (t, pw) := narrow w; .rmw op t pw
where
  narrow : AWidth → IntKind × Option NarrowWidth
    | .w8 => (if wide then .i64 else .i32, some .w8)
    | .w16 => (if wide then .i64 else .i32, some .w16)
    | .w32 => if wide then (.i64, some .w32) else (.i32, none)
    | .w64 => (.i64, none)

/-- `m_make` of a SIMD memory access. `lane` is ignored without a lane immediate. -/
def simdInstr (m : TIdx) (ma : MemArg) (lane : Nat) : SimdKind → TInstr
  | .load op => .vecLoad m op ma
  | .store => .vecStore m ma
  | .splat w => .vecLoadSplat m w ma
  | .loadLane w => .vecLoadLane m w ma lane
  | .storeLane w => .vecStoreLane m w ma lane

/-! ## Reading the immediates back

The inverses of the maps above, for the laws in `Thms`: a lowered instruction
determines the method, the memory index, the memarg, the lane and (for a narrow store)
the `i32`/`i64` choice. -/

/-- The method, memory, memarg and width choice of a scalar access. -/
def scalarOf? : TInstr → Option (TIdx × MemArg × Scalar × Bool)
  | .loadS m ma .i32 .w8 .unsigned => some (m, ma, .load8, false)
  | .loadS m ma .i32 .w16 .unsigned => some (m, ma, .load16, false)
  | .load m ma .i32 => some (m, ma, .load32, false)
  | .load m ma .i64 => some (m, ma, .load64, false)
  | .load m ma .f32 => some (m, ma, .loadf32, false)
  | .load m ma .f64 => some (m, ma, .loadf64, false)
  | .storeS m ma t .w8 => some (m, ma, .store8, t == .i64)
  | .storeS m ma t .w16 => some (m, ma, .store16, t == .i64)
  | .storeS m ma .i64 .w32 => some (m, ma, .store32, true)
  | .store m ma .i32 => some (m, ma, .store32, false)
  | .store m ma .i64 => some (m, ma, .store64, false)
  | .store m ma .f32 => some (m, ma, .storef32, false)
  | .store m ma .f64 => some (m, ma, .storef64, false)
  | _ => none

/-- `Atomics.family`: the method family of a concrete atomic operation. -/
def familyOf : AtomicOp → Family
  | .notify => .notify
  | .wait t => .wait t
  | .load t w => .load (width t w)
  | .store t w => .store (width t w)
  | .rmw op t w => .rmw op (width t w)
where
  width : IntKind → Option NarrowWidth → AWidth
    | _, some .w8 => .w8
    | _, some .w16 => .w16
    | _, some .w32 => .w32
    | .i32, none => .w32
    | .i64, none => .w64

/-- The memory, memarg, kind and lane of a SIMD memory access. -/
def simdOf? : TInstr → Option (TIdx × MemArg × SimdKind × Nat)
  | .vecLoad m op ma => some (m, ma, .load op, 0)
  | .vecStore m ma => some (m, ma, .store, 0)
  | .vecLoadSplat m w ma => some (m, ma, .splat w, 0)
  | .vecLoadLane m w ma k => some (m, ma, .loadLane w, k)
  | .vecStoreLane m w ma k => some (m, ma, .storeLane w, k)
  | _ => none

/-! ## The lowering -/

section

variable {M : Type → Type} [Monad M] [MonadExcept String M]

/-- The value of a literal immediate; the elaborator has checked it. -/
def lit (e : TypedInstr) : M Nat :=
  match intLit? e with
  | some n => pure n
  | none => throw "a memory immediate is not an integer literal"

/-- `split_labelled`: the stack operands and the labelled immediates' values. -/
def split (args : List TypedInstr) : M (List TypedInstr × List (String × Nat)) := do
  let mut pos := #[]
  let mut labels := #[]
  for a in args do
    match a.desc with
    | .labelled l e => labels := labels.push (l.desc, ← lit e)
    | _ => pos := pos.push a
  return (pos.toList, labels.toList)

def lowerAll (recur : TypedInstr → M (List TInstr)) (is : List TypedInstr) : M (List TInstr) :=
  return (← is.mapM recur).flatten

/-- Whether the value operand (the second stack operand) is an `i64`; `false` in dead
code, as upstream's `value_type`. -/
def wideValue (t : Typing) (pos : List TypedInstr) : Bool :=
  match pos with
  | _ :: v :: _ => t.valType? v == some .i64
  | _ => false

/-- A bulk `copy`/`init` whose first argument is a static name of kind `k`. -/
def named? (k : Static) (args : List TypedInstr) : Option (Ident × List TypedInstr) :=
  match args with
  | a :: rest => match static? a with
    | some (k', x) => if k' == k then some (x, rest) else none
    | none => none
  | [] => none

/-- `Validation.check_hints` on the instruction a memory-lane node lowers to. None of
them is a conditional branch, a call or a control instruction, so a hint on one is an
error (upstream reports it, on the output it validates, rather than dropping it).
Branch, frequency and call-target hints are checked in upstream's order. -/
def checkNoHints (h : Hints) : M Unit := do
  if h.branch.isSome then
    throw "A branch hint may only prefix a conditional branch (if, br_if, or br_on_*)."
  if h.freq.isSome then
    throw "An instruction-frequency hint may only prefix a call or a control instruction."
  if h.targets.isSome then
    throw "A call-target hint may only prefix an indirect call (call_ref or call_indirect)."

/-- A method on a memory `m`. -/
def lowerMemoryCall (t : Typing) (recur : TypedInstr → M (List TInstr))
    (m meth : Ident) (args : List TypedInstr) : M (Option (List TInstr)) := do
  let mi := index m
  if let some fam := Family.ofMethodName? meth.desc then
    let (pos, labels) ← split args
    let code ← lowerAll recur pos
    return some (code ++ [.atomic mi (atomicOp (wideValue t pos) fam) (memArg fam.bytes labels)])
  if let some s := Scalar.ofName? meth.desc then
    let (pos, labels) ← split args
    let code ← lowerAll recur (pos.take (if s.isStore then 2 else 1))
    return some (code ++ [scalarInstr mi (memArg s.natural labels) (wideValue t pos) s])
  if let some k := SimdKind.ofName? meth.desc then
    let (pos, labels) ← split args
    let code ← lowerAll recur pos
    let lane := (labels.lookup "lane").getD 0
    return some (code ++ [simdInstr mi (memArg k.natural labels) lane k])
  match meth.desc with
  | "size" => return some [.memorySize mi]
  | "grow" => return some ((← lowerAll recur args) ++ [.memoryGrow mi])
  | "fill" => return some ((← lowerAll recur args) ++ [.memoryFill mi])
  | "copy" =>
    match named? .memory args with
    | some (src, rest) => return some ((← lowerAll recur rest) ++ [.memoryCopy mi (index src)])
    | none => return some ((← lowerAll recur args) ++ [.memoryCopy mi mi])
  | "init" =>
    let some (seg, rest) := named? .data args | throw "`init` without a data segment"
    return some ((← lowerAll recur rest) ++ [.memoryInit mi (index seg)])
  | _ => return none

/-- A management method on a table `t`. -/
def lowerTableCall (recur : TypedInstr → M (List TInstr)) (t meth : Ident)
    (args : List TypedInstr) : M (Option (List TInstr)) := do
  let ti := index t
  match meth.desc with
  | "size" => return some [.tableSize ti]
  | "grow" => return some ((← lowerAll recur args) ++ [.tableGrow ti])
  | "fill" => return some ((← lowerAll recur args) ++ [.tableFill ti])
  | "copy" =>
    match named? .table args with
    | some (src, rest) => return some ((← lowerAll recur rest) ++ [.tableCopy ti (index src)])
    | none => return some ((← lowerAll recur args) ++ [.tableCopy ti ti])
  | "init" =>
    let some (seg, rest) := named? .elem args | throw "`init` without an element segment"
    return some ((← lowerAll recur rest) ++ [.tableInit ti (index seg)])
  | _ => return none

/-- Lower `i` if it is a memory-lane form, else `none`. `recur` lowers operands with
the full dispatcher. -/
def lower? (t : Typing) (recur : TypedInstr → M (List TInstr)) (i : TypedInstr) :
    M (Option (List TInstr)) := do
  let r ← lowerForm
  if r.isSome then checkNoHints i.hints
  return r
where
  lowerForm : M (Option (List TInstr)) := do
    match i.desc with
    | .call f args =>
      match f.desc with
      | .structGet r meth =>
        match static? r with
        | some (.memory, x) => lowerMemoryCall t recur x meth args
        | some (.table, x) => lowerTableCall recur x meth args
        | some (.data, x) => return if meth.desc == "drop" then some [.dataDrop (index x)] else none
        | some (.elem, x) => return if meth.desc == "drop" then some [.elemDrop (index x)] else none
        | none => return none
      | .path ns name =>
        if ns.desc == "atomic" && name.desc == "fence" then return some [.atomicFence]
        return none
      | _ => return none
    | .arrayGet r idx =>
      let some (.table, x) := static? r | return none
      return some ((← recur idx) ++ [.tableGet (index x)])
    | .arraySet r idx v =>
      let some (.table, x) := static? r | return none
      return some ((← recur idx) ++ (← recur v) ++ [.tableSet (index x)])
    | _ => return none

/-! ## Narrow loads under a cast -/

/-- The fused narrow load of `inner as target`, or `none` for the default cast:
* `m.load8/16(p) as i32_s/u` is `i32.load8/16_s/u`; `m.load8/16/32(p) as i64_s/u` is
  `i64.load8/16/32_s/u`;
* `m.atomic_load8/16(p) as i32_u/i64_u` is `iN.atomic.load8/16_u`;
  `m.atomic_load32(p) as i64_u` is `i64.atomic.load32_u`. There is no signed atomic
  load: the elaborator rejects `as iN_s` on an 8- or 16-bit atomic load
  (`Elab.Memory.elabCast?`), and `atomic_load32(p) as i64_s` is the default cast.

`hints` are the cast node's; a fused load carries no hint (`checkNoHints`). -/
def lowerCast? (recur : TypedInstr → M (List TInstr)) (inner : TypedInstr) (target : CastType)
    (hints : Hints := {}) : M (Option (List TInstr)) := do
  let r ← fuse
  if r.isSome then checkNoHints hints; checkNoHints inner.hints
  return r
where
  fuse : M (Option (List TInstr)) := do
    let .call f args := inner.desc | return none
    let .structGet r meth := f.desc | return none
    let some (.memory, m) := static? r | return none
    let .signedtype nt sg _ := target | return none
    let t : Option IntKind := match nt with | .i32 => some .i32 | .i64 => some .i64 | _ => none
    let some t := t | return none
    let s : Target.Signage := match sg with | .signed => .signed | .unsigned => .unsigned
    let (pos, labels) ← split args
    if let some sc := Scalar.ofName? meth.desc then
      let w : Option NarrowWidth := match sc, t with
        | .load8, _ => some .w8
        | .load16, _ => some .w16
        | .load32, .i64 => some .w32
        | _, _ => none
      let some w := w | return none
      let code ← lowerAll recur (pos.take 1)
      return some (code ++ [.loadS (index m) (memArg sc.natural labels) t w s])
    if let some (.load aw) := Family.ofMethodName? meth.desc then
      let w : Option NarrowWidth := match aw, t, s with
        | .w8, _, .unsigned => some .w8
        | .w16, _, .unsigned => some .w16
        | .w32, .i64, .unsigned => some .w32
        | _, _, _ => none
      let some w := w | return none
      let code ← lowerAll recur pos
      return some (code ++ [.atomic (index m) (.load t (some w)) (memArg aw.bytes labels)])
    return none

end

/-! ## The lane -/

/-- The memory lane (`Lower.Lane`): the memory-lane forms, then the fused narrow loads of
a cast. -/
def lane : LowerLane where
  name := "memory"
  run hooks i := do
    if let some c ← lower? (← read) hooks.lowerInstr i then return some c
    match i.desc with
    | .cast inner target => lowerCast? hooks.lowerInstr inner target i.hints
    | _ => return none

end Silmaril.Wasm.Wax.Full.Lower.Memory
