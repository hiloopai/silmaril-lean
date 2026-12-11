module

public import Silmaril.Calculi.Forsp.Machine

/-!
# Executable Forsp primitives

The binding operations work for arbitrary alphabets. The reference profile
adds signed 64-bit data, allocation identity and object-level input/output.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

variable {S D P W : Type}

/-- The key is on top. Look up the value without forcing it. -/
def pushName [DecidableEq S] (st : ListStore S D P W) : Action S D P × ListStore S D P W :=
  match st.stack with
  | .sym x :: tail =>
    match lookup x st.env with
    | some v => (.next, { st with stack := v :: tail })
    | none => (.fail (.unbound x), st)
  | [] => (.fail .underflow, st)
  | _ => (.fail .expectedSymbol, st)

/-- Extend the current lexical environment. Captured environments are unchanged. -/
def popName (st : ListStore S D P W) : Action S D P × ListStore S D P W :=
  match st.stack with
  | .sym x :: v :: tail => (.next, { st with env := (x, v) :: st.env, stack := tail })
  | _ :: _ :: _ => (.fail .expectedSymbol, st)
  | _ => (.fail .underflow, st)

namespace Reference

abbrev State := ListStore String Int64 Prim World
abbrev Reply := Action String Int64 Prim × State

def rules : Rules String World :=
  ⟨"quote", fun w => (w.fresh, { w with fresh := w.fresh + 1 })⟩

/-- The C setup order, newest first. `force`, `if` and `Y` are user programs. -/
def env : Env String Int64 Prim :=
  [(">>", .prim .rsh), ("<<", .prim .lsh), ("nand", .prim .nand), ("*", .prim .mul),
   ("-", .prim .sub), ("env", .prim .env), ("stack", .prim .stack), ("print", .prim .print),
   ("read", .prim .read), ("tag", .prim .tag), ("cswap", .prim .cswap), ("eq", .prim .eq),
   ("cdr", .prim .cdr), ("car", .prim .car), ("cons", .prim .cons),
   ("pop", .prim .pop), ("push", .prim .push)]

/-- Assign every pair occurrence in a reader tree its own identity, including
pairs inside quoted forms and thunk bodies. Re-entering code reuses these
identities. Already constructed runtime values should bypass this pass. -/
def label : Value → Nat → Value × Nat
  | .pair a d _, i =>
    let (a', j) := label a (i + 1)
    let (d', k) := label d j
    (.pair a' d' i, k)
  | v, i => (v, i)

/-- The reader produces only nil, symbols, numbers and pairs. The same
labelling pass runs on input objects when consumed by `read`. -/
def start (body : Value) (input : List Value := []) : ListConfig String Int64 Prim World :=
  let (code, fresh) := label body 1
  .start code env [] { input, fresh }

/-- Only the interned symbol `t` tests true. -/
def truth : Value := .sym "t"

/-- The reference allocates each primitive once. Outside reader programs,
allocated objects must carry consistent, unique positive labels below
`World.fresh`. Zero is a structural placeholder, unsuitable for identity tests. -/
def equal : Value → Value → Bool
  | .nil, .nil => true
  | .sym x, .sym y => x == y
  | .data n, .data m => n == m
  | .prim p, .prim q => p == q
  | .pair _ _ i, .pair _ _ j | .closure _ _ i, .closure _ _ j => i == j
  | _, _ => false

def tag : Value → Int64
  | .nil => 0
  | .sym _ => 1
  | .data _ => 2
  | .pair .. => 3
  | .closure .. => 4
  | .prim _ => 5

/-- The reference arithmetic helper converts non-numbers to zero. -/
def number : Value → Int64
  | .data n => n
  | _ => 0

/-- Materialize fresh list cells, preserving identities of their contents. -/
def stackSnapshot : List Value → Nat → Value × Nat
  | [], i => (.nil, i)
  | v :: vs, i =>
    let (tail, j) := stackSnapshot vs (i + 1)
    (.pair v tail i, j)

def envSnapshot : Env String Int64 Prim → Nat → Value × Nat
  | [], i => (.nil, i)
  | (x, v) :: es, i =>
    let (tail, j) := envSnapshot es (i + 2)
    (.pair (.pair (.sym x) v (i + 1)) tail i, j)

def binary (op : Int64 → Int64 → Int64) (st : State) : Reply :=
  match st.stack with
  | b :: a :: tail => (.next, { st with stack := .data (op (number a) (number b)) :: tail })
  | _ => (.fail .underflow, st)

/-- Primitives are atomic. On a failed guard the incoming store is retained.
Arithmetic uses Lean's wrapping Int64 operations, including masked shifts. -/
def handler : ListHandler String Int64 Prim World := fun p st =>
  let ok (xs : List Value) := (Action.next, { st with stack := xs })
  let fail (e : Fault String) := (Action.fail e, st)
  let snapshot (v : Value × Nat) :=
    (Action.next, { st with stack := v.1 :: st.stack, world := { st.world with fresh := v.2 } })
  match p, st.stack with
  | .push, _ => pushName st
  | .pop, _ => popName st
  | .eq, a :: b :: tail => ok ((if equal a b then truth else .nil) :: tail)
  | .cons, a :: b :: tail =>
    let (i, w) := rules.alloc st.world
    (.next, { st with stack := .pair a b i :: tail, world := w })
  | .car, .pair a _ _ :: tail => ok (a :: tail)
  | .cdr, .pair _ d _ :: tail => ok (d :: tail)
  | .car, _ :: _ | .cdr, _ :: _ => fail .expectedPair
  | .cswap, cond :: tail =>
    if equal cond truth then
      match tail with
      | a :: b :: rest => ok (b :: a :: rest)
      | _ => fail .underflow
    else ok tail
  | .tag, v :: tail => ok (.data (tag v) :: tail)
  | .read, _ =>
    match st.world.input with
    | [] => fail (.primitive "end of input")
    | v :: input =>
      let (v', fresh) := label v st.world.fresh
      (.next, { st with stack := v' :: st.stack, world := { st.world with input, fresh } })
  | .print, v :: tail =>
    (.next, { st with stack := tail, world := { st.world with output := st.world.output ++ [v] } })
  | .stack, _ => snapshot (stackSnapshot st.stack st.world.fresh)
  | .env, _ => snapshot (envSnapshot st.env st.world.fresh)
  | .sub, _ => binary (· - ·) st
  | .mul, _ => binary (· * ·) st
  | .nand, _ => binary (fun x y => ~~~(x &&& y)) st
  | .lsh, _ => binary (· <<< ·) st
  | .rsh, _ => binary (· >>> ·) st
  | _, _ => fail .underflow

def run (fuel : Nat) (body : Value) (input : List Value := []) :
    ListResult String Int64 Prim World :=
  Forsp.run rules handler fuel (start body input)

end Reference
end Silmaril.Calculi.Forsp
