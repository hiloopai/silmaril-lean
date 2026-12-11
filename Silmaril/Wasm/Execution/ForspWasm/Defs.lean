module

public import Silmaril.Calculi.Forsp.Machine
public import Silmaril.Wasm.Execution.Core.Step.Memory

/-!
# Compiling a straight-line Core integer fragment to Forsp

The source is `Wasm.Expr`. Integer constants become self-evaluating data.
Binary operators and full-width integer loads become names bound to
primitives. The stack is top first. The only world reads are memory loads.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForspWasm

open Silmaril.Calculi

/-- Signedness belongs to the operator. A value carries its width and all its bits. -/
structure Word where
  type : IntType
  bits : BitVec type.width
  deriving DecidableEq, Repr

def Word.val (x : Word) : Core.Val := .num ⟨.int x.type, x.bits⟩

/-- A mismatched width is rejected without truncation or extension. -/
def Word.at? (x : Word) (t : IntType) : Option (BitVec t.width) :=
  if h : x.type = t then some (h ▸ x.bits) else none

inductive Prim where
  | bin (t : IntType) (op : IntBinOp)
  | load (t : IntType) (mem : MemIdx) (arg : MemArg)
  deriving DecidableEq, Repr

/-- `none` is reserved for quote. Each primitive has a distinct name `some p`. -/
abbrev Name := Option Prim
abbrev Obj := Forsp.Obj Name Word Prim
abbrev Env := Forsp.Env Name Word Prim

/-- Memory indices are resolved through the current module into the shared store. -/
structure World (H : Type) where
  store : Core.Store H
  frame : Core.Frame

variable {H : Type}

def World.address? (w : World H) (mem : MemIdx) : Option AddrType :=
  (w.store.mem? w.frame mem).map fun (_, mi) => mi.type.address

def rules : Forsp.Rules Name (World H) := { quote := none }

/-- Register only the used names. Repeated occurrences install identical bindings. -/
def install : List Obj → Env → Env
  | [], base => base
  | .sym (some p) :: rest, base => (some p, .prim p) :: install rest base
  | _ :: rest, base => install rest base

/-- Check a stack effect and emit one Forsp instruction. Only address types are
needed at compile time. This checks neither module validity nor alignment. -/
def emit? (address? : MemIdx → Option AddrType) :
    Instr → List IntType → Option (Obj × List IntType)
  | .intConst t x, ts => some (.data ⟨t, x⟩, t :: ts)
  | .intBinOp t op, u :: v :: ts =>
      if u = t ∧ v = t then some (.sym (some (.bin t op)), t :: ts) else none
  | .intLoad t none mem arg, u :: ts =>
      if (address? mem).map AddrType.intType = some u then
        some (.sym (some (.load t mem arg)), t :: ts)
      else none
  | _, _ => none

/-- Reject the whole expression if any instruction fails its check, even after
a potentially trapping instruction. Both type lists are top first. -/
def compile? (address? : MemIdx → Option AddrType) :
    Expr → List IntType → Option (List Obj × List IntType)
  | [], ts => some ([], ts)
  | i :: is, ts => do
      let (o, us) ← emit? address? i ts
      let (os, vs) ← compile? address? is us
      return (o :: os, vs)

/-- Recover the raw instruction from an emitted object, including load immediates. -/
def instruction? : Obj → Option Instr
  | .data x => some (.intConst x.type x.bits)
  | .sym (some (.bin t op)) => some (.intBinOp t op)
  | .sym (some (.load t mem arg)) => some (.intLoad t none mem arg)
  | _ => none

inductive Trap where
  | int (reason : Numerics.IntTrap)
  | outOfBounds
  deriving DecidableEq, Repr

def Trap.fault : Trap → Forsp.Fault Name
  | .int .divideByZero => .primitive "wasm: integer divide by zero"
  | .int .overflow => .primitive "wasm: integer overflow"
  | .outOfBounds => .primitive "wasm: out of bounds memory access"

abbrev WordResult (t : IntType) := Except Trap (BitVec t.width)

def binary (t : IntType) (op : IntBinOp) (x y : BitVec t.width) : WordResult t :=
  match Numerics.intBinOp t op x y with
  | .ok z => .ok z
  | .error e => .error (.int e)

/-- The effective address is a natural number. Bounds checking precedes
little-endian decoding into a word of the requested width. -/
def load (t : IntType) (bytes : ByteArray) (i : Nat) (arg : MemArg) : WordResult t :=
  match Memory.load bytes (Core.effAddr i arg) (t.width / 8) with
  | some c => .ok (c.setWidth t.width)
  | none => .error .outOfBounds

/-- Result of one numeric or load redex, without its surrounding context. -/
def redexResult (t : IntType) : WordResult t → List Core.Admin
  | .ok z => [.plain (.intConst t z)]
  | .error _ => [.trap]

abbrev State (H : Type) := Forsp.ListStore Name Word Prim (World H)
abbrev Reply (H : Type) := Forsp.Action Name Word Prim × State H

/-- A Core trap discards the operand context and stops execution. -/
def reply (st : State H) (tail : List Obj) (t : IntType) : WordResult t → Reply H
  | .ok z => (.next, { st with stack := .data ⟨t, z⟩ :: tail })
  | .error e => (.fail e.fault, { st with stack := [] })

/-- The right operand is on top. Malformed direct calls have a separate fault
and leave the entire state unchanged. -/
def handler : Forsp.ListHandler Name Word Prim (World H) := fun p st =>
  let bad : Reply H := (.fail (.primitive "wasm: invalid primitive arguments"), st)
  match p, st.stack with
  | .bin t op, .data y :: .data x :: tail =>
      match x.at? t, y.at? t with
      | some lhs, some rhs => reply st tail t (binary t op lhs rhs)
      | _, _ => bad
  | .load t mem arg, .data addr :: tail =>
      match st.world.store.mem? st.world.frame mem with
      | some (_, mi) =>
          if addr.type = mi.type.address.intType then
            reply st tail t (load t mi.bytes addr.bits.toNat arg)
          else bad
      | none => bad
  | _, _ => bad

/-- Core places the last pushed value immediately to the left of the next instruction. -/
def values (xs : List Word) : List Core.Val := xs.reverse.map Word.val

def stack (xs : List Word) : List Obj := xs.map Forsp.Obj.data

def source (w : World H) (xs : List Word) (e : Expr) : Core.Config H :=
  ⟨w.store, w.frame, Core.vals (values xs) ++ Core.expression e⟩

def target (w : World H) (env : Env) (xs : List Word) (code : List Obj) :
    Forsp.ListConfig Name Word Prim (World H) :=
  .start (.list code) env (stack xs) w

abbrev Outcome := Except Trap (List Word)

/-- Core reduction exposes a bare trap. The primitive retains its diagnostic. -/
def sourceResult (w : World H) : Outcome → Core.Config H
  | .ok xs => ⟨w.store, w.frame, Core.vals (values xs)⟩
  | .error _ => ⟨w.store, w.frame, [.trap]⟩

def targetResult (w : World H) (env : Env) : Outcome → Forsp.ListResult Name Word Prim (World H)
  | .ok xs => .done ⟨env, stack xs, w⟩
  | .error e => .error e.fault ⟨env, [], w⟩

/-- Compile and run on the shared machine. `none` means rejection. The fuel
covers up to two transitions per instruction and a final return. -/
def execute? (w : World H) (xs : List Word) (e : Expr) (base : Env := []) :
    Option (Forsp.ListResult Name Word Prim (World H)) := do
  let (code, _) ← compile? w.address? e (xs.map Word.type)
  return Forsp.run rules handler (2 * e.length + 1) (target w (install code base) xs code)

end Silmaril.Wasm.Execution.ForspWasm
