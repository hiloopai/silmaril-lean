module

public import Import

/-! Follow one path of the pinned codec. Slots and initialized bytes hold BNIL
expressions in one free variable. The representative chooses edges and concrete
addresses. Each choice becomes an obligation, never an assumption. -/

@[expose] public section

open Silmaril.Machine.BNIL BnilVarint

namespace Paths

abbrev Result := Except String
abbrev Slots := Array (Option Expr)
abbrev Bytes := Std.HashMap UInt64 Expr

def input : Expr := .var 64 0
def lit (n : UInt64) : Expr := .literal 64 n
def word (e : Expr) : Expr := .cast .zext 64 e
def atInput (x : UInt64) (e : Expr) : Result UInt64 := eval #[some x] e

/-- A slot read takes the low bits of its backing word, including when the
    slot was last assigned by a narrower expression. No selects in this lift. -/
def subst (vs : Slots) : Expr → Option Expr
  | .literal w v => some (.literal w v)
  | .var w i => do return .cast .trunc w (word (← vs[i]?.join))
  | .cast k w a => do return .cast k w (← subst vs a)
  | .binary op a b => do return .binary op (← subst vs a) (← subst vs b)
  | .unary .. | .select .. => none

def read (vs : Slots) (e : Expr) : Result Expr :=
  match subst vs e with
  | some v => .ok v
  | none => .error s!"undefined local or unsupported expression: {repr e}"

/-- Never sequence phi updates through the new array. An absent value can
    travel through a dead phi without causing a read. -/
def edge (vs : Slots) (prev : Option Nat) (phis : List Phi) : Result Slots := do
  let mut next := vs
  for phi in phis do
    let some pred := prev | throw "entry phi"
    let some (_, src) := phi.incoming.find? (·.1 == pred) | throw "missing incoming edge"
    next := next.set! phi.dst vs[src]!
  return next

structure Event where
  tag : UInt64
  op : MemOp
  addr : UInt64
  width : Nat
  value : Expr

structure Observation where
  returns : Array Expr := #[]
  memory : Bytes := {}
  trace : Array Event := #[]

structure Path extends Observation where
  guards : Array (Expr × UInt64) := #[]
  addresses : Array (Expr × UInt64) := #[]
  blocks : Array (Nat × Nat × Nat) := #[] -- invocation, function, block
  steps : Array Nat := #[]

def layout := fixtureLayout.toMemoryLayout

def byte (e : Expr) (offset : Nat) : Expr :=
  .cast .trunc 8 (.binary .lshr (word e) (lit (8 * offset).toUInt64))

def access (x tag : UInt64) (st : Path) (addr : Expr) (width : Nat)
    (en : Endian) (payload : Option Expr) : Result (Path × Expr) := do
  let a ← atInput x addr
  checkAccess layout a width
  unless en == .little do throw "unexpected endianness"
  let mut mem := st.memory
  let (op, value) ← match payload with
    | some e => do
      unless e.width == 8 * width do throw "wrong store width"
      for i in [:width] do
        mem := mem.insert (a + i.toUInt64) (byte e i)
      pure (MemOp.store, e)
    | none => do
      unless width == 1 do throw "expected byte load"
      let some e := mem[a]? | throw s!"uninitialized byte at {a}"
      pure (MemOp.load, e)
  let next := {st with memory := mem, addresses := st.addresses.push (addr, a)}
  return ({next with trace := st.trace.push ⟨tag, op, a, width, value⟩}, value)

def enter (p : Program) (id : Nat) (args : List Expr) : Result (Nat × Slots) := do
  let some fn := p.functions[id]? | throw "missing function"
  let some first := fn.blocks[0]? | throw "missing entry block"
  unless fn.params.length == args.length do throw "arity mismatch"
  let mut vs : Slots := Array.replicate fn.locals none
  for (i, arg) in fn.params.zip args do
    vs := vs.set! i (some arg)
  return (first.label, vs)

/-- This is a limit per top-level invocation, including its tail transfer.
    Phi copies cost no source steps. Exhaustion always fails the check. -/
def budget : Nat := 141

def follow (p : Program) (x tag : UInt64) (target : Nat) (args : List Expr)
    (start : Path) : Result Path := do
  let mut id := target
  let mut (pc, vs) ← enter p id args
  let mut prev := none
  let mut st := start
  let mut steps := 0
  for _ in [:budget] do
    let some b := p.functions[id]!.blocks.find? (·.label == pc) | throw "unknown block"
    steps := steps + b.body.length + 1
    if steps > budget then throw "path exceeds source budget"
    st := {st with blocks := st.blocks.push (start.returns.size, id, pc)}
    vs ← edge vs prev b.phis
    for stmt in b.body do
      match stmt with
      | .assign dst e => vs := vs.set! dst (some (← read vs e))
      | .store w en addr e =>
        (st, _) ← access x tag st (← read vs addr) w en (some (← read vs e))
      | .load dst w en addr =>
        let (next, value) ← access x tag st (← read vs addr) w en none
        st := next
        vs := vs.set! dst (some value)
      | .call .. => throw "ordinary call outside pinned profile"
    prev := some pc
    match b.term with
    | .br dst => pc := dst
    | .condBr c yes no =>
      let test ← read vs c
      let choice ← atInput x test
      st := {st with guards := st.guards.push (test, choice)}
      pc := if choice != 0 then yes else no
    | .tailCall callee argv =>
      (pc, vs) ← enter p callee (← argv.mapM (read vs))
      id := callee
      prev := none
    | .ret e =>
      return {st with steps := st.steps.push steps, returns := st.returns.push (← read vs e)}
    | .trap => throw "unexpected trap"
  throw "unterminated path"

def summarize (p : Program) (x : UInt64) (direct : Bool) : Result Path := do
  let buf := lit fixtureLayout.buffer.base
  let frame := lit fixtureABI.frame
  let put := if direct then fixtureABI.helper else fixtureABI.put
  let st ← follow p x Phase.encode.code put [buf, input, frame] {}
  let st ← follow p x Phase.decode.code fixtureABI.get [buf, lit fixtureLayout.result.base, frame] st
  follow p x Phase.measure.code fixtureABI.length [input, frame] st

end Paths
