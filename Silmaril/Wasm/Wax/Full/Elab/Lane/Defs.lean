module

public import Silmaril.Wasm.Wax.Full.Elab.Conversion.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Types.Defs

@[expose] public section

/-! # The lane API of the elaborator

Typing is split into lanes, which are developed in parallel. A lane lives in its own
`Elab/<Lane>/` module and provides an `ElabLane`: a function that, given the `Hooks` of
the shared dispatcher, elaborates the instructions it owns and **declines** (returns
`none`) every other instruction. The shared dispatcher (`Elab.Body`) handles the core
(the numeric operators and conversions, and the locals lane). It tries the registered
lanes in order (`Elab.Registry`) and reports an instruction that no lane takes,
naming the lane that owns it (`laneOf`).

Rules for a lane:
* Decline before changing any state. Decide from the instruction's shape and from
  reads of the environment (`resolveVariable`, `read`), and only then elaborate.
* Elaborate sub-instructions through `Hooks.elabInstr` and statement sequences through
  `Hooks.elabSeq`. Never call another lane directly.
* Use the shared helpers below for stacks, labels and joins, so that every lane
  agrees on reachability and branch targets.
* Upstream's typer is `src/lib-wax/typing.ml` at commit
  `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. Each lane cites the functions it
  transcribes.

The lanes and their owners are listed in `docs/projects/wasm-wax-full-lowering.md`
("Typing (T6)").
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- `resolve_omitted_valtype`: pin a value's type for an unannotated binding. -/
def resolveOmitted (loc : Loc) (c : Cell) : ElabM IValType := do
  let v : IValType ← match ← getT c with
    | .valtype v => pure v
    | .largeInt => pure i64
    | .number | .int | .int8 | .int16 | .unknown | .error | .collecting _ => pure i32
    | .float => pure f64
    | .null => pure ⟨.ref ⟨true, .none⟩, none⟩
    | .unknownRef => pure ⟨.ref ⟨false, .none⟩, none⟩
  setT c (.valtype v)
  let _ := loc
  return v

def annot (cells : Array Cell) (loc : Loc) : Annot := ⟨cells, loc⟩

/-- The single value of an expression. -/
def one (i : TypedInstr) : ElabM Cell :=
  match i.info.cells.toList with
  | [c] => pure c
  | _ => fail i.info.loc "expected one value"

/-- The lane that owns an instruction this file does not elaborate. -/
def laneOf {ι : Type} : InstrDesc ι → String
  | .block .. | .loop .. | .while_ .. | .if_ .. | .br .. | .brIf .. | .brTable .. | .return_ ..
  | .dispatch .. | .match_ .. | .select .. | .unreachable => "control"
  | .path .. => "paths (`v128::` simd, `atomic::` memory, `i64::` calls, `k::new`/`bind` handlers)"
  | .call .. | .tailCall .. | .labelled .. => "calls"
  | .tryTable .. | .try_ .. | .tryCatch .. | .throw .. | .throwRef .. | .contNew .. | .contBind ..
  | .suspend .. | .resume .. | .resumeThrow .. | .resumeThrowRef .. | .switch .. | .on .. => "handlers"
  | .ifAnnotation .. => "module (conditional compilation)"
  | .hole => "locals (stack holes)"
  | _ => "gc"

/-- Operations on reference types that the gc lane supplies to every lane (wired by
the registry). A field left at its default decides nothing. -/
structure RefOps where
  /-- `join_value_types` when one side is a reference, `null` or an unknown reference:
  the joined value's cell (a fresh cell holding the upper bound), or `none` if the gc
  lane is not wired. -/
  join : Loc → Cell → Cell → ElabM (Option Cell) := fun _ _ _ => pure none
  /-- `subtype` of a reference value against an expected reference type: `some true`
  accepts (settling the value), `some false` rejects, `none` leaves it to `Env.check`
  (equal types, `null`, unknown references). -/
  sub : Loc → Cell → IValType → ElabM (Option Bool) := fun _ _ _ => pure none
  /-- `==`/`!=` when an operand is a reference (`ref.eq`): the result cell, or `none` if
  the gc lane is not wired. -/
  eq : Loc → Cell → Cell → ElabM (Option Cell) := fun _ _ _ => pure none

/-- The shared dispatcher, as seen by a lane. -/
structure Hooks where
  /-- Elaborate one instruction (any lane). -/
  elabInstr : Instr Loc → ElabM TypedInstr
  /-- Elaborate a statement sequence in a fresh scope: the typed statements, the values
  they leave, and whether the end is reachable. -/
  elabSeq : List (Instr Loc) → ElabM (List TypedInstr × Array Cell × Bool)
  /-- The reference operations (gc lane). -/
  refs : RefOps := {}
  /-- Elaborate in check position against an expected type (`check_instruction`): a lane
  may use the expected type (for example to name an omitted struct type); otherwise the
  instruction is elaborated and then checked with `checkWith`. -/
  elabChecked : IValType → Instr Loc → ElabM TypedInstr := fun _ _ => throw ⟨⟨0, 0⟩, "elabChecked not wired"⟩
  /-- `elabSeq` for a body whose single result type is known (`block_contents`): when
  the statements before it leave nothing, a trailing construction or parameterless
  block is elaborated in check position against that type (`classifyTrailing`). -/
  elabSeqAt : Option IValType → List (Instr Loc) → ElabM (List TypedInstr × Array Cell × Bool) :=
    fun _ => elabSeq
  /-- `elabSeqAt` for a body entered with values on the stack (block parameters, a
  handler's payload): the statements' holes can take them, and the values left at the
  end include those not taken. -/
  elabSeqFrom : Array Cell → Option IValType → List (Instr Loc) →
      ElabM (List TypedInstr × Array Cell × Bool) :=
    fun entry r body => do
      let (out, stack, reach) ← elabSeqAt r body
      return (out, entry ++ stack, reach)

instance : Inhabited Hooks :=
  ⟨{ elabInstr := fun _ => throw default, elabSeq := fun _ => throw default }⟩

/-- A lane of the elaborator. -/
structure ElabLane where
  name : String
  /-- Elaborate an owned instruction, or decline with `none` without changing state. -/
  run : Hooks → Instr Loc → ElabM (Option TypedInstr)

/-- `val_lub` of two values: equal types join; flexible numbers unify as the arithmetic
operators do; references are joined by `RefOps.join`. Returns the joined value's cell:
`a` for numbers, possibly a fresh cell for references. -/
def joinCells (h : Hooks) (loc : Loc) (a b : Cell) : ElabM Cell := do
  let ta ← getT a
  let tb ← getT b
  let isRefish (t : InferredType) : Bool := match t with
    | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => true
    | _ => false
  if isRefish ta || isRefish tb then
    if ta.same tb then return a
    match ← h.refs.join loc a b with
    | some c => return c
    | none => fail loc "joining reference types is elaborated by the gc lane"
  match ta, tb with
  | .valtype x, .valtype y =>
    if x.typ.same y.typ then pure a
    else fail loc "the branches of this construct have different types"
  | .unknown, _ => do mergeT a b tb; pure a
  | _, .unknown => do mergeT a b ta; pure a
  | _, _ => do checkNum loc a b; pure a

/-- Join a list of exits (each the values delivered at one exit) into result cells. -/
def joinExits (h : Hooks) (loc : Loc) : List (Array Cell) → ElabM (Array Cell)
  | [] => pure #[]
  | e :: es => do
    let mut res := e
    for e' in es do
      unless e'.size == res.size do fail loc "the exits of this block deliver different numbers of values"
      let mut next := #[]
      for (a, b) in res.toList.zip e'.toList do next := next.push (← joinCells h loc a b)
      res := next
    return res

/-- `check` with the gc lane's reference subtyping. -/
def checkWith (h : Hooks) (loc : Loc) (c : Cell) (expected : IValType) : ElabM Unit := do
  match expected.typ, ← getT c with
  | .ref _, .valtype ⟨.ref _, _⟩ | .ref _, .null | .ref _, .unknownRef =>
    match ← h.refs.sub loc c expected with
    | some true => pure ()
    | some false => fail loc "type mismatch"
    | none => check loc c expected
  | _, _ => check loc c expected

/-- A block's parameters (`do`, `loop`, `if`, `try_table`, legacy `try`): the arguments its statement took off the stack
(`Elab.seqWith`), checked against the declared parameter types. The body starts with
values of those types on its stack. -/
def takeArgs (h : Hooks) (loc : Loc) (typ : FuncType) : ElabM (Array Cell) := do
  if typ.params.isEmpty then return #[]
  let args := (← get).blockArgs
  modify fun s => { s with blockArgs := #[] }
  unless args.size == typ.params.length do
    fail loc "a block with parameters takes its arguments off the stack; it cannot be used as an operand"
  let mut entry := #[]
  for (a, p) in args.toList.zip typ.params do
    let t ← resolveValType p.loc p.desc.2
    checkWith h p.loc a t
    entry := entry.push (← fresh (.valtype t))
  return entry

def markUnreachable : ElabM Unit := modify fun s => { s with reachable := false }

/-- Check values against target cells (declared types are concrete). -/
def checkValues (h : Hooks) (loc : Loc) (vals targets : Array Cell) : ElabM Unit := do
  unless vals.size == targets.size do
    fail loc s!"expected {targets.size} values, got {vals.size}"
  for (v, t) in vals.toList.zip targets.toList do
    match ← getT t with
    | .valtype it => checkWith h loc v it
    | _ => discard <| joinCells h loc v t

/-- The index of a label in the label stack (innermost first). -/
def findLabel (l : Label) : ElabM Nat := do
  match (← get).labels.findIdx? (·.name == some l.desc) with
  | some k => pure k
  | none => fail l.loc s!"unknown label `{l.desc}`"

/-- Deliver values to a label: checked against declared targets, or collected while the
block's results are being inferred. Marks the label taken. -/
def deliver (h : Hooks) (loc : Loc) (l : Label) (vals : Array Cell) : ElabM Unit := do
  let k ← findLabel l
  let info := (← get).labels[k]!
  match info.targets with
  | some ts => do
    checkValues h loc vals ts
    modify fun s => { s with labels := s.labels.set k { info with taken := true } }
  | none => modify fun s =>
      { s with labels := s.labels.set k { info with collected := vals :: info.collected, taken := true } }

/-- Run `k` with a label pushed (declared targets, or `none` to infer); returns `k`'s
result and the label's final state (collected values, whether it was taken). The local
scope and the label stack are restored afterwards; branches to outer labels made inside
`k` are kept. -/
def withLabel {α : Type} (name : Option String) (targets : Option (Array Cell)) (k : ElabM α) :
    ElabM (α × LabelInfo) := do
  let saved := (← get).locals
  modify fun s => { s with labels := ⟨name, targets, [], false⟩ :: s.labels }
  let r ← k
  let info ← match (← get).labels with
    | i :: _ => pure i
    | [] => fail ⟨0, 0⟩ "label stack underflow"
  modify fun s => { s with labels := s.labels.tail, locals := saved }
  return (r, info)

/-- `classify_trailing`: whether a block's trailing instruction takes the block's single
result type as its expected type. Upstream classifies it as needing the context (a
construction whose type the context pins: a struct, an array, a string, a cast `null`)
or as resolving its own type (a nested block without parameters); either qualifies. -/
def classifyTrailing : InstrDesc Loc → Bool
  | .struct .. | .structDesc .. | .structDefaultDesc _ | .structDefault _ | .array .. | .arrayDefault ..
  | .arrayFixed .. | .arraySegment .. | .string .. => true
  | .if_ _ typ .. | .block _ typ _ | .loop _ typ _ | .tryTable _ typ .. | .try_ _ typ .. | .tryCatch _ typ .. =>
    typ.params.isEmpty
  | .cast e _ => isNullInit e
  -- A `select` qualifies when a branch needs the context; it has no check mode of its
  -- own, so elaborating it in check position is the same as checking it afterwards.
  | _ => false
where
  isNullInit : Instr Loc → Bool
    | .mk .null _ _ => true
    | .mk (.cast e _) _ _ => isNullInit e
    | _ => false

/-! ## Stack holes (`count_holes`, `with_holes`)

A hole `_` stands for a value left on the stack by the statements before it. A statement
with `n` holes takes the top `n` values, the first hole the deepest. Holes are matched to
values in emission order, and no instruction may be emitted before a hole of the same
statement (`before_hole`), since it would sit above the hole's value. Holes inside a
nested block, `while`, `dispatch` or `match` belong to that construct's own statements. -/

/-- Operands in emission order: a call's callee and a descriptor are emitted last;
`select` emits its condition last. -/
def holeEvents.children : InstrDesc Loc → List (Instr Loc)
  | .binOp _ a b | .arrayGet a b | .array _ a b | .arraySegment _ _ a b => [a, b]
  | .arraySet a b c => [a, b, c]
  | .call f args | .tailCall f args => args ++ [f]
  | .if_ _ _ c _ _ => [c]
  | .let_ _ (some v) | .set _ _ v | .tee _ v | .labelled _ v | .unOp _ v | .cast v _
  | .test v _ | .nonNull v | .br _ (some v) | .brIf _ v | .on v _ | .brTable _ v
  | .brOnNull _ v | .brOnNonNull _ v | .brOnCast _ _ v | .brOnCastFail _ _ v
  | .arrayDefault _ v | .throwRef v | .contNew _ v | .return_ (some v)
  | .structDefaultDesc v | .getDescriptor v | .structGet v _ => [v]
  | .castDesc a _ b | .brOnCastDescEq _ _ a b | .brOnCastDescEqFail _ _ a b
  | .structSet a _ b => [a, b]
  | .struct _ fs => fs.filterMap (·.2)
  | .structDesc d fs => fs.filterMap (·.2) ++ [d]
  | .sequence l | .arrayFixed _ l | .contBind _ _ l | .suspend _ l | .resume _ _ l
  | .resumeThrow _ _ _ l | .resumeThrowRef _ _ l | .switch _ _ l | .throw _ l => l
  | .select c a b => [a, b, c]
  | _ => []

/-- What an instruction emits before its operands. A compound assignment `x op= e` reads
its target (`local.get`/`global.get x`, at the identifier's location) before `e`: upstream
types it as `BinOp (op, Get x, e)`, so a hole in `e` would sit below that read and is
rejected (`before_hole`). Not recursive: it contributes no operand to walk. -/
def holeEvents.prefix : InstrDesc Loc → List (Bool × Loc)
  | .set x (some _) _ => [(false, x.loc)]
  | _ => []

/-- Every operand is strictly smaller than the instruction it belongs to (`sizeOf`): the
termination measure of `holeEvents`. -/
theorem holeEvents.children_sizeOf_lt {d : InstrDesc Loc} {c : Instr Loc}
    (h : c ∈ holeEvents.children d) : sizeOf c < sizeOf d := by
  have hl : ∀ {l : List (Instr Loc)}, c ∈ l → sizeOf c < sizeOf l :=
    fun h => List.sizeOf_lt_of_mem h
  have hf : ∀ {fs : List (Ident × Option (Instr Loc))}, c ∈ fs.filterMap (·.2) →
      sizeOf c < sizeOf fs := by
    intro fs h
    obtain ⟨⟨x, o⟩, hm, ho⟩ := List.mem_filterMap.1 h
    cases ho
    have := List.sizeOf_lt_of_mem hm
    simp at this; omega
  cases d <;> simp only [holeEvents.children] at h
  all_goals try (simp at h; done)
  all_goals try (rcases List.mem_append.1 h with h | h)
  all_goals try (have := hl h; simp at this ⊢ <;> omega)
  all_goals try (have := hf h; simp at this ⊢ <;> omega)
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                 rcases h with rfl | rfl | rfl <;> simp <;> omega)
  all_goals
    rename_i o
    cases o <;> simp at h
    subst h; simp; omega

/-- The emission events of an operand tree, in order: `(true, loc)` for a hole (an
ascribed hole `_ as t` emits nothing either), `(false, loc)` for an emitted
instruction, including what an instruction emits before its operands
(`holeEvents.prefix`). Only the operand positions `count_holes` descends into are walked.

The walk is unbounded: it recurses on every operand (`holeEvents.children`), by
well-founded recursion on `sizeOf`, so it is total on every tree without a depth bound. -/
def holeEvents (i : Instr Loc) : List (Bool × Loc) :=
  match _h : i.desc with
  | .hole => [(true, i.info)]
  | .cast ⟨.hole, l, _⟩ (.ascribed _) => [(true, l)]
  | d => holeEvents.prefix d ++ (holeEvents.children d).attach.flatMap (fun c => holeEvents c.1) ++
      [(false, i.info)]
termination_by sizeOf i
decreasing_by
  cases i
  have hd : (Instr.mk _ _ _ : Instr Loc).desc = _ := _h
  dsimp only [Instr.desc] at hd
  subst hd
  have := holeEvents.children_sizeOf_lt c.2
  simp only [Instr.mk.sizeOf_spec]; omega

/-- **The unfolding of `holeEvents`**, its stable interface for proofs: a hole is one hole event;
otherwise what the instruction emits first (`holeEvents.prefix`), the events of every operand
(`holeEvents.children`), in order, then the instruction.
There is no depth bound: this holds for every tree. -/
theorem holeEvents_eq (i : Instr Loc) :
    holeEvents i = match i.desc with
      | .hole => [(true, i.info)]
      | .cast ⟨.hole, l, _⟩ (.ascribed _) => [(true, l)]
      | d => holeEvents.prefix d ++ (holeEvents.children d).flatMap holeEvents ++
          [(false, i.info)] := by
  rw [holeEvents]
  split <;> simp_all [List.flatMap_subtype]

/-- The parameter count of a block-like statement, which takes its arguments off the
stack. -/
def blockParams : InstrDesc Loc → Nat
  | .block _ t _ | .loop _ t _ | .if_ _ t .. | .tryTable _ t .. | .try_ _ t .. | .tryCatch _ t .. =>
    t.params.length
  | _ => 0

/-- The values a statement takes off a stack of `height` values: a block's parameters,
or, for a statement-level `#[if]`, the whole stack. The `#[if]` is transparent to the
stack: its branches run on what the statements before it left (upstream inlines the
chosen branch). -/
def statementArgs (height : Nat) (d : InstrDesc Loc) : Nat :=
  if d matches .ifAnnotation .. then height else blockParams d

/-- `count_holes`. -/
def countHoles (i : Instr Loc) : Nat := ((holeEvents i).filter (·.1)).length

/-- The struct literals, whose field order is the declared one. -/
def isStructLit : InstrDesc Loc → Bool
  | .struct .. | .structDesc .. => true
  | _ => false

/-- **The order witness** for `before_hole` (#8400): `holeEvents`, except that at a struct
literal (`.struct`, `.structDesc`) the hole events of **all** its operands come first, then
their emission events, then the literal itself. For `.structDesc` the operands are the fields
and the descriptor (`holeEvents.children` lists the descriptor last), so the descriptor's
events are grouped with the fields', not kept after them. That is sound because the level
check (`declaredEvents … (some d)`) places the descriptor last, as it is emitted; the
exhaustive model in `Lower.GC.Tests` checks both this choice and the alternative (descriptor
events kept after the grouped fields), and both decide exactly the declared rule.

Only the struct literals' own field order is type directed; every other operand order is
syntactic, so the witness keeps it. Grouping a literal's holes first can only drop "emission
before hole" pairs that lie wholly inside that literal's operands, which `structHoles` checks
in declared order when the literal is elaborated; every pair with an event outside the
literal keeps its order, since the literal's events stay contiguous. `beforeHole` (the
statement-wide check of `seqWith`) runs on it; `structHoles` uses it for its fields' subtrees,
so each literal checks only its own level.

Counting and binding do not use it: `countHoles` and `seqWith`'s hole locations stay on
`holeEvents`, whose hole events are the same multiset in a different order.

It fixes verdicts, not every diagnostic position: when the hole is outside a literal and the
first value emitted before it lies inside the literal, written out of declared order, the
witness's first emission is the first such value in source order, where upstream reports the
first in declared order. `seqWith` reports the declared-order one where the literal's type is
known by syntax (`beforeHolePos`). -/
def witnessEvents (i : Instr Loc) : List (Bool × Loc) :=
  match _h : i.desc with
  | .hole => [(true, i.info)]
  | .cast ⟨.hole, l, _⟩ (.ascribed _) => [(true, l)]
  | d =>
    let inner := (holeEvents.children d).attach.flatMap (fun c => witnessEvents c.1)
    let inner := if isStructLit d then inner.filter (·.1) ++ inner.filter (!·.1) else inner
    holeEvents.prefix d ++ inner ++ [(false, i.info)]
termination_by sizeOf i
decreasing_by
  cases i
  have hd : (Instr.mk _ _ _ : Instr Loc).desc = _ := _h
  dsimp only [Instr.desc] at hd
  subst hd
  have := holeEvents.children_sizeOf_lt c.2
  simp only [Instr.mk.sizeOf_spec]; omega

/-- The first emitted value followed by a hole, in an event list: the rule of `before_hole`,
shared by the verdict (`beforeHole`, on the witness) and the reported location
(`beforeHolePos`, on the declared-order event model). -/
def firstBeforeHole (ev : List (Bool × Loc)) : Option Loc :=
  match ev.findIdx? (!·.1) with
  | some k => if (ev.drop k).any (·.1) then some ev[k]!.2 else none
  | none => none

/-- The emitted instruction that precedes a hole of the statement (`before_hole`), in the order
witness (`witnessEvents`): inside a struct literal, the declared order is checked when the
literal is elaborated (`Elab.GC.structHoles`). -/
def beforeHole (i : Instr Loc) : Option Loc :=
  firstBeforeHole (witnessEvents i)

/-! ### The position `before_hole` reports

`beforeHole` decides whether a statement is rejected; it does not always find the value
upstream reports. Upstream reports the first value **emitted** before a hole, and a struct
literal emits its fields in declared order, which the witness does not know. When every
struct literal of the statement resolves to a type by syntax alone, `declaredOrderEvents`
gives a **syntax-derived model** of the statement's emission order, and the position is read
from it (`beforeHolePos`); otherwise the witness's position is kept. The model is not proved
to match elaboration's emission order: that agreement is checked on fixtures
(`tests/wax-full/gc/holes/positions.txt`, `Lower.GC.Tests`). Either way only the location of
the `before_hole` diagnostic depends on it, never whether it is reported, nor its message. -/

/-- The declared type tables, as the gc lane reads them (`GC.GCEnv.ofModuleEnv`): from the
recorded recursion groups, else reconstructed from the flat list. -/
def ModuleEnv.typeTable (env : ModuleEnv) : GC.TypeTable :=
  if env.recGroups.isEmpty then GC.TypeTable.ofFlat env.types
  else GC.TypeTable.ofRecTypes (env.recGroups.map fun g => g.filterMap fun n =>
    (env.types.lookup n).map fun st => ⟨(⟨n, ⟨0, 0⟩⟩, st), ⟨0, 0⟩⟩)

/-- A value type with its aliases expanded by production's `resolveValType`, the same function
`fieldValType` uses, run on its own: it only reads the module environment (`Fragment`'s
`resolveValType_state`), so any state gives the same result. `none` where it fails: an
unbound alias, or a chain longer than the alias count (a cycle). -/
def resolvedValType? (env : ModuleEnv) (t : ValType) : Option ValType :=
  match resolveValType ⟨0, 0⟩ t env {} with
  | .ok (r, _) => some r.typ
  | .error _ => none

/-- The type name a value type `v` gives a literal checked against it, its aliases expanded by
`resolve` (`resolvedValType?`): a reference to a declared type. -/
def valRefName? (resolve : ValType → Option ValType) (v : ValType) : Option Ident :=
  match resolve v with
  | some (.ref ⟨_, .type_ x⟩) | some (.ref ⟨_, .exact x⟩) => some x
  | _ => none

/-- The type name a struct field or array element of declared type `ft` gives a literal checked
against it: `expectedName (fieldValType ft)`, as `GC.structFields` and `construct?` check it.
A value type has its aliases expanded by `resolve` (`valRefName?`); a packed type reads as
`i32`, so it gives none. -/
def fieldRefName? (resolve : ValType → Option ValType) (ft : FieldType) : Option Ident :=
  match ft.typ with
  | .value v => valRefName? resolve v
  | .packed _ => none

/-- The expected type an array allocation gives its operands, computed once per node. The
array's type is resolved as `construct?` resolves it (`resolveName`): the written name, else
the expected type the allocation itself gets (`expected`). Here that comes from an enclosing
struct field, an enclosing array's element type, or the annotation of a `let` with a single
annotated binding (`letAnnotation?`); an unwritten array typed by a return type, a call
parameter or a `let` with several bindings stays unresolved. It gives the element type's name, and whether every operand takes it (`[A| e, …]`'s elements)
or only the first (`[A| e; n]`'s initial value; `holeEvents.children` lists it before the
length). `construct?` checks those operands against `A`'s element type (`fieldValType`,
then `expectedName` in `checked`), and the length against `i32`. The element type is read with the same lookup as
`lookupArray` (`GC.TypeTable.arrayField?`). A missing entry (an unwritten array with no expected type, a name that
is not an array type, a packed or scalar element type, or an alias that `resolve` cannot
expand) is no expected type. An element type written through value-type aliases is expanded
as `fieldValType` expands it (`valRefName?`). Only a literal that neither its written name nor its field set resolves can
change: it now takes the element type, as `construct?` does. -/
def arrayOperandExpected (T : GC.TypeTable) (resolve : ValType → Option ValType)
    (expected : Option Ident) : InstrDesc Loc → Option Ident × Bool
  | .arrayFixed ty _ => (elem (ty <|> expected), true)
  | .array ty _ _ => (elem (ty <|> expected), false)
  | _ => (none, false)
where
  elem (ty : Option Ident) : Option Ident :=
    ty.bind fun ty => (T.arrayField? ty.desc).bind (fieldRefName? resolve)

/-- The annotation a `let` checks its initializer against: a single annotated binding with an
initializer elaborates it in check position (`Elab.Body`'s `let_` arm, `hooks.elabChecked`
on `resolveValType t`); any other `let` (several bindings, none annotated, no initializer)
does not. The initializer is the `let`'s only operand (`holeEvents.children`). -/
def letAnnotation? : InstrDesc Loc → Option ValType
  | .let_ [(_, some t)] (some _) => some t
  | _ => none

/-- A syntax-derived model of a statement's emission events **in declared order** (`holeEvents`
with each struct literal's fields in its type's order, a punned field counting as an emitted
value), or `none` when that order is not known by syntax alone. It does not type anything,
and is not proved to match elaboration:
* a `.struct` literal is resolved as `construct?` resolves it (`GC.TypeTable.structName?`):
  its written name, else its unique field set, else the type of the enclosing literal's field
  it fills, or the element type of the array it is an element (or initial value) of
  (`arrayOperandExpected`), or the annotation of a `let` with a single annotated binding that
  it initializes (`letAnnotation?`), each read with its aliases expanded (`fieldRefName?
  resolve`, `valRefName? resolve`). A struct literal that is itself such a `let`'s
  initializer is modelled too, but its holes are all inside the literal, so `beforeHole`
  never rejects that statement and `structHoles` reports it during elaboration. Other
  expected types (a return type, a call parameter, a `let` with several bindings) are not
  followed, so a literal they alone resolve gives `none`;
* it gives `none` for the failures it can see by syntax and type lookup: a malformed field
  *shape* (fields not exactly the type's, each once), a name that is not a declared struct,
  and a type with a descriptor clause (allocated without one). These are failures
  `construct?` would report, and the position stays the witness's. It does **not** detect
  every literal elaboration rejects: a field value of the wrong type, for one, is not seen,
  so such a statement (still rejected with `before_hole` first, as on main) reports the
  declared-order position;
* a descriptor allocation `{descriptor(d)| …}` whose descriptor is a bare read `.get x` is
  resolved by `desc d`, the struct type the descriptor operand describes, when the caller
  knows it (`localDescTarget?`). The arm itself admits only `.get`: it lists the descriptor as
  one emitted value with no hole, which is exactly a bare read's events. `desc` is not
  consulted for any other operand, which gives `none`, as does `desc d = none`: the type then
  comes from typing the descriptor. Resolved, its fields are read
  in that type's declared order, then the descriptor (emitted last, as `struct.new_desc` takes
  it), under the same shape checks as a `.struct` literal.

Total (well-founded on `sizeOf`) and pure. `declaredOrderEvents` is this model with no
descriptor resolution. -/
def declaredOrderEventsWith (desc : Instr Loc → Option Ident) (T : GC.TypeTable)
    (resolve : ValType → Option ValType) (expected : Option Ident) (i : Instr Loc) :
    Option (List (Bool × Loc)) :=
  match _h : i.desc with
  | .hole => some [(true, i.info)]
  | .cast ⟨.hole, l, _⟩ (.ascribed _) => some [(true, l)]
  | .structDesc d fs => do
    -- Only a bare read is resolved: its events are one emitted value, no hole (see below).
    let name ← if d.desc matches .get _ then desc d else none
    let decl ← T.structFields? name.desc
    -- Where `construct?` rejects the allocation (`lookupStruct`, `structFields`), the
    -- position stays the witness's.
    if decl.any (·.1.desc == spliceFieldName) then none
    if !(decl.length == fs.length &&
        decl.all fun (n, _) => (fs.filter (·.1.desc == n.desc)).length == 1) then none
    let field (p : {f // f ∈ fs}) : Option (String × List (Bool × Loc)) :=
      match _hv : p.1.2 with
      | some v =>
        let fexp := (decl.find? (·.1.desc == p.1.1.desc)).bind (fieldRefName? resolve ·.2)
        (declaredOrderEventsWith desc T resolve fexp v).map (p.1.1.desc, ·)
      | none => some (p.1.1.desc, [(false, p.1.1.loc)])
    let evs ← fs.attach.mapM field
    -- `desc` resolves only a bare local read, which emits one value and holds no hole.
    return decl.flatMap (fun (n, _) => ((evs.find? (·.1 == n.desc)).map (·.2)).getD []) ++
      [(false, d.info), (false, i.info)]
  | .struct ty fs => do
    let name ← T.structName? ty (fs.map (·.1.desc)) i.info expected
    let decl ← T.structFields? name.desc
    -- Where `construct?` rejects the literal (`lookupStruct`, `requireNoDescriptor`,
    -- `structFields`), the position stays the witness's.
    if (T.lookup name.desc).any (·.sub.descriptor.isSome) ||
        decl.any (·.1.desc == spliceFieldName) then none
    if !(decl.length == fs.length &&
        decl.all fun (n, _) => (fs.filter (·.1.desc == n.desc)).length == 1) then none
    let field (p : {f // f ∈ fs}) : Option (String × List (Bool × Loc)) :=
      match _hv : p.1.2 with
      | some v =>
        let fexp := (decl.find? (·.1.desc == p.1.1.desc)).bind (fieldRefName? resolve ·.2)
        (declaredOrderEventsWith desc T resolve fexp v).map (p.1.1.desc, ·)
      | none => some (p.1.1.desc, [(false, p.1.1.loc)])
    let evs ← fs.attach.mapM field
    return decl.flatMap (fun (n, _) => ((evs.find? (·.1 == n.desc)).map (·.2)).getD []) ++
      [(false, i.info)]
  | d => do
    let ae := match letAnnotation? d with
      | some t => (valRefName? resolve t, false)
      | none => arrayOperandExpected T resolve expected d
    let evs ← (holeEvents.children d).attach.mapIdxM
      (fun k c => declaredOrderEventsWith desc T resolve (if ae.2 || k == 0 then ae.1 else none) c.1)
    return holeEvents.prefix d ++ evs.flatten ++ [(false, i.info)]
termination_by sizeOf i
decreasing_by
  all_goals
    cases i
    first
    | (have hd : (Instr.mk _ _ _ : Instr Loc).desc = _ := _h
       dsimp only [Instr.desc] at hd
       subst hd
       have hc : v ∈ holeEvents.children (.struct ty fs) :=
         List.mem_filterMap.2 ⟨p.1, p.2, _hv⟩
       have := holeEvents.children_sizeOf_lt hc
       simp only [Instr.mk.sizeOf_spec]; omega)
    | (have hd : (Instr.mk _ _ _ : Instr Loc).desc = _ := _h
       dsimp only [Instr.desc] at hd
       subst hd
       have hc : v ∈ holeEvents.children (.structDesc d fs) :=
         List.mem_append_left _ (List.mem_filterMap.2 ⟨p.1, p.2, _hv⟩)
       have := holeEvents.children_sizeOf_lt hc
       simp only [Instr.mk.sizeOf_spec]; omega)
    | (have hd : (Instr.mk _ _ _ : Instr Loc).desc = _ := _h
       dsimp only [Instr.desc] at hd
       subst hd
       have := holeEvents.children_sizeOf_lt c.2
       simp only [Instr.mk.sizeOf_spec]; omega)

/-- The stateless model (`declaredOrderEventsWith` resolving no descriptor allocation). -/
def declaredOrderEvents (T : GC.TypeTable) (resolve : ValType → Option ValType)
    (expected : Option Ident) (i : Instr Loc) : Option (List (Bool × Loc)) :=
  declaredOrderEventsWith (fun _ => none) T resolve expected i

/-- The struct type a descriptor operand describes, when it is a bare read of a local whose
cell is settled at an **exact** reference to a type with a `describes` clause, the type
`construct?`'s `descOperand` would take (`descriptorTarget`, then its exactness check). Read
from the state as it is: the innermost binding (`State.locals`, as `resolveVariable`), its cell
in the store, nothing settled or elaborated. `none` for anything else: an operand that is not a
bare local read (a global, a function, a call, a field access, a cast, a block), a local not
yet initialized (`State.uninit`), an unsettled or non-reference cell, a non-exact reference, a
type with no `describes`. -/
def localDescTarget? (T : GC.TypeTable) (σ : State) (d : Instr Loc) : Option Ident :=
  match d.desc with
  | .get x => do
    let li ← σ.locals.lookup x.desc
    if σ.uninit.contains li.cell then none
    match σ.store.get li.cell with
    | .valtype ⟨.ref ⟨_, .exact y⟩, _⟩ => (T.lookup y.desc).bind (·.sub.describes)
    | _ => none
  | _ => none

/-- The location `before_hole` reports, once `beforeHole i = some l` has rejected the
statement: the first value emitted before a hole in declared order, when that order is known
(`declaredOrderEventsWith`, descriptor allocations resolved by `localDescTarget?` in the state
`σ` at the rejection) and shows one; otherwise `l`. Pure: it reads the module's types and the
state, and changes neither. -/
def beforeHolePos (env : ModuleEnv) (σ : State) (i : Instr Loc) (l : Loc) : Loc :=
  ((declaredOrderEventsWith (localDescTarget? env.typeTable σ) env.typeTable
    (resolvedValType? env) none i).bind firstBeforeHole).getD l

/-- The stack value a hole at `loc` stands for (`pop_parameter`): the one assigned to
its location, else the next one (holes written without distinct locations). -/
def takeHole (loc : Loc) : ElabM (Option Cell) := do
  let hs := (← get).holes
  let k? := hs.findIdx? (·.1 == loc) <|> (if hs.isEmpty then none else some 0)
  match k? with
  | some k =>
    modify fun s => { s with holes := hs.eraseIdx k }
    return some hs[k]!.2
  | none => return none

/-- A statement that is itself a stack-polymorphic instruction (`unreachable`, `br`,
`br_table`, `return`, `throw`, `throw_ref`, `become`). After one, the operand stack of the
enclosing frame is polymorphic: the values below are dropped, and what follows is stacked
on a polymorphic base. A block, `if` or `loop` whose own body diverges is not one: as in
WebAssembly, the frame's stack continues after it. -/
def stackPolymorphic {ι : Type} : InstrDesc ι → Bool
  | .unreachable | .br .. | .brTable .. | .return_ .. | .throw .. | .throwRef .. | .tailCall .. => true
  | _ => false

/-- A statement typed inline in its frame rather than as a block of its own: `dispatch` and
`match` (the block sequence they stand for, `lowerDispatch`, `lowerMatch`, whose last arm
or default is in the frame) and a statement-level `#[if]` (upstream inlines the chosen
branch). When such a statement leaves its frame unreachable, a stack-polymorphic
instruction ran in the frame itself. -/
def inlineStatement {ι : Type} : InstrDesc ι → Bool
  | .dispatch .. | .match_ .. | .ifAnnotation .. => true
  | _ => false

/-- One statement's effect on its frame's stack (`seqWith`): after a stack-polymorphic
instruction the values below are dropped and the base becomes polymorphic; any other
statement pushes its values. A statement that diverges inside a nested construct (a block,
`if` or `loop` whose body does not complete) is not stack-polymorphic: as in WebAssembly,
the frame's stack continues after it with the construct's results. An inline statement
(`inlineStatement`) entered on a reachable frame and left unreachable (`reachableAfter`)
counts as stack-polymorphic. -/
def stackAfter {ι : Type} (d : InstrDesc ι) (cells : Array Cell) (reachableAfter : Bool)
    (stack : Array Cell) (poly : Bool) : Array Cell × Bool :=
  if stackPolymorphic d || (!poly && inlineStatement d && !reachableAfter) then (#[], true)
  else (stack ++ cells, poly)

/-- The values at a block's end against its result targets (`pop_vals` at `end`). At a
reachable end they are exactly the results. After a stack-polymorphic instruction the
stack below them is polymorphic: they need only match the results' suffix, and may not
outnumber them. -/
def checkEnd (h : Hooks) (loc : Loc) (reach : Bool) (stack targets : Array Cell) : ElabM Unit := do
  if reach then checkValues h loc stack targets
  else
    if stack.size > targets.size then fail loc "This value remains on the stack."
    checkValues h loc stack (targets.extract (targets.size - stack.size) targets.size)

/-- Whether a function's unreachable end may take its results from its last statement
(`elabFuncWith.divergentInferred`): only when that statement, a nested construct, did not
complete (`retagLastBlock`). Not after a top-level stack-polymorphic instruction, where the stack is
already polymorphic and upstream keeps the block resultless (`unreachable; do {
unreachable; }`), and not when values are already on the stack, where the retagged block
would push extra values (`unreachable; 0; do { unreachable; }`, `1.5; do { return …; }`). -/
def retagEnd (stack : Array Cell) (body : List TypedInstr) : Bool :=
  stack.isEmpty && !body.any (fun j => stackPolymorphic j.desc)

/-- A block's fall-through as an exit for result inference: the values at a reachable end,
or those pushed after the last stack-polymorphic instruction (upstream infers
`do { unreachable; 0.5; }` as `f64`). -/
def endExits (reach : Bool) (stack : Array Cell) : List (Array Cell) :=
  if reach || !stack.isEmpty then [stack] else []

/-- One production iteration of `seqWith`, factored only to expose its run equation to proofs. -/
abbrev seqWithStep (recur : Instr Loc → ElabM TypedInstr)
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (n k : Nat) (j : Instr Loc) (out : Array TypedInstr) (stack0 : Array Cell) (poly : Bool) :
    ElabM (Array TypedInstr × Array Cell × Bool) := do
  let mut stack := stack0
  modify fun s => { s with reachable := !poly }
  -- Whether this is the trailing value-producer, decided on the stack before it.
  let checkedHere := k + 1 == n && stack.isEmpty && (← get).reachable && classifyTrailing j.desc
  let h := countHoles j
  let mut taken : Array Cell := #[]
  -- `with_holes`: the statement's holes take the top of the stack.
  if h > 0 then
    if let some l := beforeHole j then
      fail (beforeHolePos (← read) (← get) j l) "This expression occurs before a hole `_`."
    if stack.size ≥ h then
      taken := stack.extract (stack.size - h) stack.size
      stack := stack.extract 0 (stack.size - h)
    else if (← get).reachable then
      fail j.info s!"Expecting {h} value(s) from the stack, but there are {stack.size}."
    else
      -- Below an unreachable point the stack is polymorphic: missing values are fresh.
      let mut missing := #[]
      for _ in [0:h - stack.size] do missing := missing.push (← fresh .unknown)
      taken := missing ++ stack
      stack := #[]
  let locs := (holeEvents j).filterMap fun (b, l) => if b then some l else none
  -- A block with parameters takes its arguments off the stack, below its holes'.
  let p := statementArgs stack.size j.desc
  let mut args : Array Cell := #[]
  if p > 0 then
    if stack.size ≥ p then
      args := stack.extract (stack.size - p) stack.size
      stack := stack.extract 0 (stack.size - p)
    else if (← get).reachable then
      fail j.info s!"Expecting {p} argument(s) from the stack, but there are {stack.size}."
    else
      let mut missing := #[]
      for _ in [0:p - stack.size] do missing := missing.push (← fresh .unknown)
      args := missing ++ stack
      stack := #[]
  modify fun s => { s with holes := locs.zip taken.toList, blockArgs := args }
  let j' ← match trailing with
    | some (t, checked) => if checkedHere then checked t j else recur j
    | none => recur j
  unless (← get).holes.isEmpty do
    fail j.info "a hole `_` of this statement was not elaborated"
  unless (← get).blockArgs.isEmpty do
    fail j.info "the arguments this block took off the stack were not used"
  let out := out.push j'
  let (stackAfter', poly') := stackAfter j.desc j'.info.cells (← get).reachable stack poly
  return (out, stackAfter', poly')

/-- A statement sequence in a fresh scope, parameterized by the instruction elaborator:
the typed statements, the values left at the end, and whether the end is reachable.
After a stack-polymorphic instruction (`stackPolymorphic`) the stack restarts on a
polymorphic base, and the values pushed after it, dead or not, are what an unreachable
end returns (checked with `checkEnd`). A divergence through a nested construct (a block,
`if` or `loop` whose body does not complete) leaves the frame reachable for typing: the
values that follow are stacked and the end is checked exactly, as in WebAssembly. An
inline statement (`dispatch`, `match`, a statement-level `#[if]`) that leaves the frame
unreachable counts as stack-polymorphic (`stackAfter`).

With `trailing := some (t, checked)`, the last statement is elaborated with `checked`
(check position against `t`) when the stack is empty and reachable before it and it
qualifies (`classifyTrailing`), as upstream's `block_contents` does. -/
def seqWith (recur : Instr Loc → ElabM TypedInstr) (body : List (Instr Loc))
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)) := none)
    (initial : Array Cell := #[]) :
    ElabM (List TypedInstr × Array Cell × Bool) := do
  let saved := (← get).locals
  let savedUninit := (← get).uninit
  let savedHoles := (← get).holes
  modify fun s => { s with reachable := true }
  let mut out := #[]
  let mut stack := initial
  -- Whether a stack-polymorphic instruction has run in this frame (`stackPolymorphic`).
  let mut poly := false
  let n := body.length
  for (j, k) in body.zipIdx do
    -- At each statement's entry, `State.reachable` is the frame's reachability for typing:
    -- false exactly after a stack-polymorphic instruction in the frame (`stackAfter`). It is
    -- not runtime reachability: a statement after a nested divergence (a block or `if` whose
    -- body did not complete) is reachable for typing, and a block after a stack-polymorphic
    -- instruction (whose end the block reset to reachable) is not. The trailing check
    -- position and the hole and argument fallbacks below read it.
    modify fun s => { s with reachable := !poly }
    -- Whether this is the trailing value-producer, decided on the stack before it.
    let checkedHere := k + 1 == n && stack.isEmpty && (← get).reachable && classifyTrailing j.desc
    -- `with_holes`: the statement's holes take the top of the stack.
    let h := countHoles j
    let mut taken : Array Cell := #[]
    if h > 0 then
      if let some l := beforeHole j then
        fail (beforeHolePos (← read) (← get) j l) "This expression occurs before a hole `_`."
      if stack.size ≥ h then
        taken := stack.extract (stack.size - h) stack.size
        stack := stack.extract 0 (stack.size - h)
      else if (← get).reachable then
        fail j.info s!"Expecting {h} value(s) from the stack, but there are {stack.size}."
      else
        -- Below an unreachable point the stack is polymorphic: missing values are fresh.
        let mut missing := #[]
        for _ in [0:h - stack.size] do missing := missing.push (← fresh .unknown)
        taken := missing ++ stack
        stack := #[]
    let locs := (holeEvents j).filterMap fun (b, l) => if b then some l else none
    -- A block with parameters takes its arguments off the stack, below its holes'.
    let p := statementArgs stack.size j.desc
    let mut args : Array Cell := #[]
    if p > 0 then
      if stack.size ≥ p then
        args := stack.extract (stack.size - p) stack.size
        stack := stack.extract 0 (stack.size - p)
      else if (← get).reachable then
        fail j.info s!"Expecting {p} argument(s) from the stack, but there are {stack.size}."
      else
        let mut missing := #[]
        for _ in [0:p - stack.size] do missing := missing.push (← fresh .unknown)
        args := missing ++ stack
        stack := #[]
    modify fun s => { s with holes := locs.zip taken.toList, blockArgs := args }
    let j' ← match trailing with
      | some (t, checked) => if checkedHere then checked t j else recur j
      | none => recur j
    unless (← get).holes.isEmpty do
      fail j.info "a hole `_` of this statement was not elaborated"
    unless (← get).blockArgs.isEmpty do
      fail j.info "the arguments this block took off the stack were not used"

    out := out.push j'
    (stack, poly) := stackAfter j.desc j'.info.cells (← get).reachable stack poly
  -- The frame's end is reachable for typing unless a stack-polymorphic instruction ran: then
  -- the stack holds the values pushed after it. `State.reachable` is left as the last
  -- statement set it: when the frame was reachable at its entry, whether its end is
  -- reachable from there (it falls through, in WebAssembly's structural sense; a nested
  -- divergence inside it does not count). The function end reads it (`retagLastBlock`).
  let reach := !poly
  modify fun s => { s with holes := savedHoles, blockArgs := #[] }
  -- Locals initialized inside the sequence count as uninitialized again after it.
  modify fun s => { s with locals := saved, seqUninit := s.uninit
                           uninit := savedUninit ++ s.uninit.filter (· ∉ savedUninit) }
  return (out.toList, stack, reach)

/-- A lane written against the `elab? (recur) i` signature. -/
def ElabLane.ofRecur (name : String)
    (f : (Instr Loc → ElabM TypedInstr) → Instr Loc → ElabM (Option TypedInstr)) : ElabLane :=
  ⟨name, fun h i => f h.elabInstr i⟩

/-- What the dispatcher runs with: the lanes in order, and the reference operations. -/
structure Config where
  lanes : List ElabLane := []
  refs : RefOps := {}
  /-- Check modes (`check_instruction`) of the lanes that have one: elaborate an owned
  instruction against an expected type, or decline. -/
  checked : List (Hooks → IValType → Instr Loc → ElabM (Option TypedInstr)) := []
  /-- Owner replay (upstream's per-run typing of a function body): the run owning each
  branch of a statement-level `#[if]`. When set, a function body is elaborated once per
  run, each under its own environment (`ModuleEnv.selection`, `ModuleEnv.run`): at a
  statement-level `#[if]` only the selected side is elaborated, recorded when the run
  owns it (`State.replayed`), and the other side is the recording its owner made. -/
  replay : Option (Loc → Bool → Option Nat) := none
  /-- Owner replay for a partial reference lowering (`Pipeline.Provenance`): a side with
  no recording is a hole (an empty placeholder) even in the lowered run. -/
  replayPartial : Bool := false

end Silmaril.Wasm.Wax.Full.Elab
