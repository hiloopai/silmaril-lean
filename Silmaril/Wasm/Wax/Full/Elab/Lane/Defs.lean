module

public import Silmaril.Wasm.Wax.Full.Elab.Conversion.Defs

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

instance : Inhabited Hooks :=
  ⟨{ elabInstr := fun _ => throw default, elabSeq := fun _ => throw default }⟩

/-- A lane of the elaborator. -/
structure ElabLane where
  name : String
  /-- Elaborate an owned instruction, or decline with `none` without changing state. -/
  run : Hooks → Instr Loc → ElabM (Option TypedInstr)
  /-- Elaborate an owned instruction in check position against an expected type, or
  decline. A lane without a check mode leaves the default. -/
  runChecked : Hooks → IValType → Instr Loc → ElabM (Option TypedInstr) := fun _ _ _ => pure none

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

/-- A statement sequence in a fresh scope, parameterized by the instruction elaborator:
the typed statements, the values left at the end, and whether the end is reachable.
Values of statements after the code became unreachable are not part of the stack. -/
def seqWith (recur : Instr Loc → ElabM TypedInstr) (body : List (Instr Loc)) :
    ElabM (List TypedInstr × Array Cell × Bool) := do
  let saved := (← get).locals
  modify fun s => { s with reachable := true }
  let mut out := #[]
  let mut stack := #[]
  for j in body do
    let j' ← recur j
    out := out.push j'
    if (← get).reachable then stack := stack ++ j'.info.cells
  let reach := (← get).reachable
  modify fun s => { s with locals := saved }
  return (out.toList, stack, reach)

/-- A lane written against the `elab? (recur) i` signature. -/
def ElabLane.ofRecur (name : String)
    (f : (Instr Loc → ElabM TypedInstr) → Instr Loc → ElabM (Option TypedInstr)) : ElabLane :=
  { name, run := fun h i => f h.elabInstr i }

/-- What the dispatcher runs with: the lanes in order, and the reference operations. -/
structure Config where
  lanes : List ElabLane := []
  refs : RefOps := {}

end Silmaril.Wasm.Wax.Full.Elab
