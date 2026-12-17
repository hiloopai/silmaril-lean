module

public import Silmaril.Wasm.Execution.ForthEngine.Defs

/-! # Resident Forth as a list machine

Stacks are top first. A step consumes at most one allocation decision and
one external reply. There are no byte addresses in this semantics.
-/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthEngine.Machine

structure State where
  code : List InstrPair := []
  pc : Cell := 0
  data : List Cell := []
  ret : List Cell := []
  deriving DecidableEq, Repr

def Fits (b : Bounds) (s : State) : Prop :=
  s.code.length ≤ b.code.toNat ∧ s.data.length ≤ b.data.toNat ∧ s.ret.length ≤ b.returns.toNat

/-- The operand list uses Wasm declaration order. The untouched part of the
stack remains private and top first. -/
structure Request where
  id : Cell
  args : List Cell
  outputs : Nat
  rest : List Cell
  deriving DecidableEq, Repr

/-- Observations for one step. A missing arity includes an unregistered word.
The allocation oracle receives a required count, including the new slot.
Only the returning interpreter uses `invoke`. -/
structure Env where
  need : Nat → Bool := fun _ => true
  arity : Cell → Option (Nat × Nat) := fun _ => none
  invoke : Cell → List Cell → (q : Nat) → {out : List Cell // out.length = q} :=
    fun _ _ q => ⟨List.replicate q 0, List.length_replicate⟩

def reset : State := {}

def enter (s : State) (pc : Cell) : State × Status :=
  if pc.toNat < s.code.length then ({ s with pc, ret := [] }, .ok) else (s, .badPC)

def append (b : Bounds) (env : Env) (s : State) (w : InstrPair) : State × Status :=
  if b.code.toNat ≤ s.code.length then (s, .codeLimit)
  else if env.need (s.code.length + 1) then ({ s with code := s.code ++ [w] }, .ok)
  else (s, .allocation)

def push (b : Bounds) (env : Env) (s : State) (x : Cell) : State × Status :=
  if b.data.toNat ≤ s.data.length then (s, .dataLimit)
  else if env.need (s.data.length + 1) then ({ s with data := x :: s.data }, .ok)
  else (s, .allocation)

def peek (s : State) (i : Cell) : BitVec 64 :=
  match s.data[i.toNat]? with
  | some x => x.zeroExtend 64
  | none => -1

def State.fetch (s : State) : Option InstrPair := s.code[s.pc.toNat]?

def State.next (s : State) (data : List Cell) : State :=
  { s with pc := s.pc + 1, data }

def preflight (b : Bounds) (env : Env) (s : State) (id : Cell) : Except Status Request :=
  match env.arity id with
  | none => .error .unavailable
  | some (p, q) =>
    if s.data.length < p then .error .underflow
    else
      let n := s.data.length - p + q
      if b.data.toNat < n then .error .dataLimit
      else if p < q && !env.need n then .error .allocation
      else .ok ⟨id, (s.data.take p).reverse, q, s.data.drop p⟩

def commit (s : State) (req : Request) (out : List Cell) : State :=
  s.next (out.reverse ++ req.rest)

inductive Action where
  | done (result : State × Status)
  | external (req : Request)
  deriving DecidableEq, Repr

def Action.finish (env : Env) (s : State) : Action → State × Status
  | .done r => r
  | .external req => (commit s req (env.invoke req.id req.args req.outputs).val, .ok)

def growData (b : Bounds) (env : Env) (s : State) (x : Cell) : State × Status :=
  let (t, status) := push b env s x
  if status = .ok then (s.next t.data, .ok) else (s, status)

/-- Reserve the final depth once, before changing the stack or PC. -/
def growTo (b : Bounds) (env : Env) (s : State) (ys : List Cell) : State × Status :=
  if b.data.toNat < ys.length then (s, .dataLimit)
  else if env.need ys.length then (s.next ys, .ok)
  else (s, .allocation)

def binary (s : State) (f : Cell → Cell → Except Status Cell) : State × Status :=
  match s.data with
  | y :: x :: xs =>
    match f x y with
    | .error e => (s, e)
    | .ok z => (s.next (z :: xs), .ok)
  | _ => (s, .underflow)

def quotient (x y : Cell) : Except Status Cell :=
  if y = 0 then .error .divZero
  else if x = 0x80000000 ∧ y = -1 then .error .divOverflow
  else .ok (x.sdiv y)

def remainder (x y : Cell) : Except Status Cell :=
  if y = 0 then .error .divZero else .ok (x.srem y)

/-- Execute a decoded instruction, stopping at a provider boundary. -/
def dispatch (b : Bounds) (env : Env) (s : State) (op : Op) (imm : Cell) : Action :=
  match op with
  | .halt => .done (s, .halt)
  | .lit => .done (growData b env s imm)
  | .dup => .done <| match s.data with
    | x :: _ => growData b env s x
    | _ => (s, .underflow)
  | .over => .done <| match s.data with
    | _ :: y :: _ => growData b env s y
    | _ => (s, .underflow)
  | .drop => .done <| match s.data with
    | _ :: xs => (s.next xs, .ok)
    | _ => (s, .underflow)
  | .swap => .done <| match s.data with
    | x :: y :: xs => (s.next (y :: x :: xs), .ok)
    | _ => (s, .underflow)
  | .rot => .done <| match s.data with
    | x :: y :: z :: xs => (s.next (z :: x :: y :: xs), .ok)
    | _ => (s, .underflow)
  | .zeroEq => .done <| match s.data with
    | x :: xs => (s.next ((if x = 0 then -1 else 0) :: xs), .ok)
    | _ => (s, .underflow)
  | .nip => .done <| match s.data with
    | x :: _ :: xs => (s.next (x :: xs), .ok)
    | _ => (s, .underflow)
  | .tuck => .done <| match s.data with
    | x :: y :: xs => growTo b env s (x :: y :: x :: xs)
    | _ => (s, .underflow)
  | .twoDup => .done <| match s.data with
    | x :: y :: xs => growTo b env s (x :: y :: x :: y :: xs)
    | _ => (s, .underflow)
  | .twoDrop => .done <| match s.data with
    | _ :: _ :: xs => (s.next xs, .ok)
    | _ => (s, .underflow)
  | .add => .done (binary s fun x y => .ok (x + y))
  | .sub => .done (binary s fun x y => .ok (x - y))
  | .mul => .done (binary s fun x y => .ok (x * y))
  | .eq => .done (binary s fun x y => .ok (if x = y then -1 else 0))
  | .lt => .done (binary s fun x y => .ok (if x.slt y then -1 else 0))
  | .div => .done (binary s quotient)
  | .mod => .done (binary s remainder)
  | .and => .done (binary s fun x y => .ok (x &&& y))
  | .or => .done (binary s fun x y => .ok (x ||| y))
  | .xor => .done (binary s fun x y => .ok (x ^^^ y))
  | .jump => .done <| if imm.toNat < s.code.length then ({ s with pc := imm }, .ok)
    else (s, .badPC)
  | .jz => .done <| match s.data with
    | [] => (s, .underflow)
    | x :: xs =>
      if x ≠ 0 then (s.next xs, .ok)
      else if imm.toNat < s.code.length then ({ s with pc := imm, data := xs }, .ok)
      else (s, .badPC)
  | .call => .done <|
    if s.code.length ≤ imm.toNat then (s, .badPC)
    else if b.returns.toNat ≤ s.ret.length then (s, .returnLimit)
    else if env.need (s.ret.length + 1) then
      ({ s with pc := imm, ret := (s.pc + 1) :: s.ret }, .ok)
    else (s, .allocation)
  | .ret => .done <| match s.ret with
    | [] => (s, .halt)
    | pc :: rs =>
      if pc.toNat < s.code.length then ({ s with pc, ret := rs }, .ok)
      else (s, .badPC)
  | .builtin => match preflight b env s imm with
    | .error e => .done (s, e)
    | .ok req => .external req

def exec (b : Bounds) (env : Env) (s : State) (op : Op) (imm : Cell) : State × Status :=
  (dispatch b env s op imm).finish env s

def openStep (b : Bounds) (env : Env) (s : State) : Action :=
  match s.fetch with
  | none => .done (s, .badPC)
  | some (tag, imm) =>
    match Op.decode tag with
    | none => .done (s, .badOp)
    | some op => dispatch b env s op imm

def step (b : Bounds) (env : Env) (s : State) : State × Status :=
  (openStep b env s).finish env s

/-- Returning interpreter with fixed observations. A nonzero status stops
execution. Fuel exhaustion returns the current state for resumption. -/
def run (b : Bounds) (env : Env) : Nat → State → State × Status
  | 0, s => (s, .ok)
  | n+1, s =>
    let (t, status) := step b env s
    if status = .ok then run b env n t else (t, status)

end Silmaril.Wasm.Execution.ForthEngine.Machine
