module

public import Silmaril.Calculi.Forsp.Reference
public import Std.Data.HashMap

/-!
# Forsp with observable stack and environment cells

A ticket denotes an allocation, independent of the contents of the cell.
Only reflection needs to turn tickets into ordinary object labels. It
reserves a consecutive block from the reference world's fresh counter.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp.Sharing

open Reference (Prim Value World State Reply)

abbrev Bindings := Env String Int64 Prim
abbrev Cfg := ListConfig String Int64 Prim World
abbrev Out := ListResult String Int64 Prim World

structure Ticket where
  block : Nat
  offset : Nat
  deriving Repr, DecidableEq

/-- Sealed blocks have immutable base addresses. The pending block has
issued offsets but has yet to receive its base. -/
structure Arena where
  bases : Array Nat := #[]
  pending : Nat := 0
  deriving Repr

def Arena.next (a : Arena) : Ticket := ⟨a.bases.size, a.pending⟩

def Arena.reserve (a : Arena) (count : Nat) : Arena :=
  { a with pending := a.pending + count }

def Arena.seal (a : Arena) (base : Nat) : Arena :=
  ⟨a.bases.push base, 0⟩

def Arena.address (a : Arena) (base : Nat) (t : Ticket) : Nat :=
  a.bases[t.block]?.getD base + t.offset

/-- Each stack ticket denotes one cell. Each environment ticket denotes
the dotted key/value cell and the immediately following list cell. -/
structure Roots where
  arena : Arena := {}
  stack : List Ticket := []
  env : List Ticket := []
  callers : List (List Ticket) := []
  captures : Std.HashMap Nat (List Ticket) := {}

def Roots.drop (r : Roots) (n : Nat) : Roots :=
  { r with stack := r.stack.drop n }

def Roots.push (r : Roots) : Roots :=
  { r with stack := r.arena.next :: r.stack, arena := r.arena.reserve 1 }

def Roots.bind (r : Roots) : Roots :=
  { r with env := r.arena.next :: r.env, arena := r.arena.reserve 2 }

def Roots.initial : Roots :=
  Reference.env.foldl (fun r _ => r.bind) {}

/-- Check length and strictly decreasing, positive addresses. This also
protects the entry points that take hand-built machine configurations. -/
def stackImage : List Value → List Nat → Nat → Option Value
  | [], [], _ => some .nil
  | v :: vs, i :: is, bound =>
    if 0 < i ∧ i < bound then (stackImage vs is i).map (fun tail => .pair v tail i)
    else none
  | _, _, _ => none

def envImage : Bindings → List Nat → Nat → Option Value
  | [], [], _ => some .nil
  | (x, v) :: vs, i :: is, bound =>
    if 0 < i ∧ i + 1 < bound then
      (envImage vs is i).map (fun tail => .pair (.pair (.sym x) v i) tail (i + 1))
    else none
  | _, _, _ => none

def Roots.limit (r : Roots) (st : State) := st.world.fresh + r.arena.pending

/-- The cutoff protects ordinary pair, closure and reader allocations
against reuse of an exposed address. -/
def reflected (st : State) (v : Value) (limit : Nat) : Reply :=
  (.next, { st with stack := v :: st.stack, world := { st.world with fresh := limit } })

/-- Only the two primitive indices can observe internal spines. Resolve
their names through the ordinary lexical environment like any other word. -/
def image (r : Roots) (p : Prim) (st : State) : Option Value :=
  let address := r.arena.address st.world.fresh
  match p with
  | .stack => stackImage st.stack (r.stack.map address) (r.limit st)
  | .env => envImage st.env (r.env.map address) (r.limit st)
  | _ => none

/-- With no image, use the reference handler. This covers ordinary
primitives and gives fresh snapshots to inconsistent hand-built roots. -/
def handler (r : Roots) : ListHandler String Int64 Prim World := fun p st =>
  match image r p st with
  | some v => reflected st v (r.limit st)
  | none => Reference.handler p st

/-- Mirror the *successful* primitive's pops and pushes. In particular
a true cswap rebuilds both cells even when their contents are equal. -/
def Roots.afterPrim (r : Roots) (p : Prim) (st : State) : Roots :=
  match p with
  | .stack | .env => ({ r with arena := r.arena.seal st.world.fresh } : Roots).push
  | .read => r.push
  | .print => r.drop 1
  | .pop => (r.drop 2).bind
  | .push | .car | .cdr | .tag => (r.drop 1).push
  | .cons | .eq | .sub | .mul | .nand | .lsh | .rsh => (r.drop 2).push
  | .cswap =>
    match st.stack with
    | cond :: _ =>
      if Reference.equal cond Reference.truth then (r.drop 3).push.push else r.drop 1
    | [] => r

/-- Called only on a live transition. The closure ID selects the lexical
root saved at creation. Caller roots follow the core continuation. -/
def Roots.advance (r : Roots) (before after : Cfg) : Roots :=
  match before.ctrl with
  | .code .nil =>
    match r.callers with
    | caller :: callers => { r with env := caller, callers }
    | [] => r
  | .code (.pair cmd ..) =>
    match after.ctrl with
    | .force .. => r
    | .code _ =>
      match cmd with
      | .nil | .pair .. =>
        { r.push with captures := r.captures.insert before.store.world.fresh r.env }
      | _ => r.push
  | .code _ => r
  | .force (.closure _ _ id) _ =>
    { r with env := r.captures[id]?.getD [], callers := r.env :: r.callers }
  | .force (.prim p) _ => r.afterPrim p before.store
  | .force _ _ => r.push

/-- Retain the roots alongside a suspended result when resuming. -/
structure Machine where
  result : Out
  roots : Roots

def start (body : Value) (input : List Value := []) : Machine :=
  ⟨.more (Reference.start body input), .initial⟩

/-- Run the shared core for one transition. Terminal faults preserve the
incoming roots as well as the reference guard's store. -/
def step (c : Cfg) (r : Roots) : Machine :=
  let out := Forsp.step Reference.rules (handler r) c
  ⟨out, match out with | .more d => r.advance c d | _ => r⟩

def drive : Nat → Machine → Machine
  | 0, m => m
  | n + 1, ⟨.more c, r⟩ => drive n (step c r)
  | _ + 1, m => m

def run (fuel : Nat) (body : Value) (input : List Value := []) : Machine :=
  drive fuel (start body input)

end Silmaril.Calculi.Forsp.Sharing
