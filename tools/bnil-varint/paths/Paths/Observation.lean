module

public import Paths.Symbolic

/-! The common specification fixes both the chronology and the final image.
The last two bands have nine encoded bytes but different measure returns. -/

@[expose] public section

open Silmaril.Machine.BNIL BnilVarint

namespace Paths

def cut (i : Nat) : Nat :=
  if i == 0 then 0 else min (2^64) (2^(7*i))

def cells : List UInt64 :=
  layout.regions.flatMap fun r => (List.range r.size).map fun i => r.base + i.toUInt64

def digit (shift : Nat) (more : Bool) : Expr :=
  let low := Expr.binary .and (.binary .lshr input (lit shift.toUInt64)) (lit 127)
  .binary .or low (lit (if more then 128 else 0))

/-- Independent of the program, block labels, local names and choice of tier.
    The scratch array is filled low group first, then its first byte is fixed
    up and the array is copied backwards. The fast paths write high addresses first. -/
def expected (length : Nat) (direct : Bool) : Observation := Id.run do
  let n := min length 9
  let buf := fixtureLayout.buffer.base
  let tmp := fixtureLayout.scratch.base
  let res := fixtureLayout.result.base
  let encoded (i : Nat) :=
    if n == 9 then
      if i == 8 then Expr.binary .and input (lit 255) else digit (57 - 7*i) true
    else digit (7*(n-1-i)) (i+1 < n)
  let mut trace : Array Event := #[]
  let mut mem : Bytes := {}
  if n == 9 || (!direct && n ≤ 2) then
    for i in (List.range n).reverse do
      trace := trace.push ⟨0, .store, buf + i.toUInt64, 1, encoded i⟩
  else
    for i in [:n] do
      trace := trace.push ⟨0, .store, tmp + i.toUInt64, 1, digit (7*i) true⟩
      mem := mem.insert (tmp + i.toUInt64) (encoded (n-1-i))
    trace := trace.push ⟨0, .load, tmp, 1, digit 0 true⟩
    trace := trace.push ⟨0, .store, tmp, 1, digit 0 false⟩
    for i in [:n] do
      trace := trace.push ⟨0, .load, tmp + (n-1-i).toUInt64, 1, encoded i⟩
      trace := trace.push ⟨0, .store, buf + i.toUInt64, 1, encoded i⟩
  for i in [:n] do
    mem := mem.insert (buf + i.toUInt64) (encoded i)
    trace := trace.push ⟨1, .load, buf + i.toUInt64, 1, encoded i⟩
  trace := trace.push ⟨1, .store, res, 8, input⟩
  for i in [:8] do
    mem := mem.insert (res + i.toUInt64) (byte input i)
  return ⟨#[lit n.toUInt64, lit n.toUInt64, lit length.toUInt64], mem, trace⟩

structure Claim where
  label : String
  lhs : Expr
  rhs : Expr

/-- Structural mismatches are unconditional failures. All other obligations
    are joined in *one* conjunction under just the input band. -/
def claims (s : Path) (spec : Observation) : Result (Array Claim) := do
  unless s.returns.size == 3 && s.trace.size == spec.trace.size &&
      s.addresses.size == s.trace.size do throw "incorrect result shape"
  let mut goals := #[]
  for ((e, v), i) in s.guards.zipIdx do
    goals := goals.push ⟨s!"guard_{i}", e, lit v⟩
  for ((e, a), i) in s.addresses.zipIdx do
    goals := goals.push ⟨s!"address_{i}", e, lit a⟩
  for (e, i) in s.returns.zipIdx do
    goals := goals.push ⟨s!"return_{i}", e, spec.returns[i]!⟩
  for (e, i) in s.trace.zipIdx do
    let some t := spec.trace[i]? | throw "missing specification event"
    unless e.tag == t.tag && e.op == t.op && e.addr == t.addr && e.width == t.width do
      throw s!"event {i} metadata or order mismatch"
    goals := goals.push ⟨s!"payload_{i}", e.value, t.value⟩
  for addr in cells do
    match s.memory[addr]?, spec.memory[addr]? with
    | none, none => pure ()
    | some v, some w => goals := goals.push ⟨s!"byte_{addr}", v, w⟩
    | _, _ => throw s!"initialization mismatch at {addr}"
  return goals

/-- Exercise the production source interpreter at independent points, including
    interior points which were not used to select the path. -/
def witness (p : Program) (direct : Bool) (x : UInt64) (s : Path) (goals : Array Claim) :
    Result Unit := do
  let calls := invocations fixtureABI fixtureLayout x direct
  let r ← runInvocations p layout calls {} budget
  unless r.returns == (← s.returns.mapM (atInput x)) do throw "return mismatch"
  let trace ← s.trace.mapM fun e => do
    let v ← atInput x e.value
    pure (⟨e.tag, e.op, e.addr, e.width, v⟩ : MemEvent)
  unless r.state.trace == trace do throw "trace mismatch"
  for a in cells do
    let actual := (r.state.memory[a]?).map UInt8.toUInt64
    unless actual == (← (s.memory[a]?).mapM (atInput x)) do throw s!"snapshot mismatch at {a}"
  for g in goals do
    unless (← atInput x g.lhs) == (← atInput x g.rhs) do throw s!"failed {g.label}"

end Paths
