module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Defs
public import Silmaril.Calculi.Forth.Variants.Defs

/-! # Executing structured Forth independently of the instruction array -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source

open Silmaril.Calculi.Forth.Concrete (Prim)
open Silmaril.Calculi.Forth.Variants.Signed (apply)

/-- Core Forth operations with the repository's signed, top-first semantics.
Division is separate because the engine faults on MIN / -1. -/
def ordinary? : Op → Option Prim
  | .dup => some (.stack .dup)
  | .drop => some (.stack .drop)
  | .swap => some (.stack .swap)
  | .over => some (.stack .over)
  | .rot => some (.stack .rot)
  | .nip => some (.stack .nip)
  | .tuck => some (.stack .tuck)
  | .twoDup => some (.stack .twoDup)
  | .twoDrop => some (.stack .twoDrop)
  | .zeroEq => some .zeroEq
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .eq => some .eq
  | .lt => some .lt
  | _ => none

/-- Pure stack meaning. The two partial arithmetic operations share the
engine's scalar quotient and remainder specifications. -/
def calculate (op : Op) (imm : Cell) (xs : List Cell) : Except Status (List Cell) :=
  match ordinary? op with
  | some p => (apply p xs).mapError fun _ => .underflow
  | none =>
    match op, xs with
    | .lit, _ => .ok (imm :: xs)
    | .div, y :: x :: rest => (Machine.quotient x y).map (· :: rest)
    | .mod, y :: x :: rest => (Machine.remainder x y).map (· :: rest)
    | .and, y :: x :: rest => .ok ((x &&& y) :: rest)
    | .or, y :: x :: rest => .ok ((x ||| y) :: rest)
    | .xor, y :: x :: rest => .ok ((x ^^^ y) :: rest)
    | _, _ => .error .underflow

/-- Only a growing stack requires a free slot. -/
def checkGrowth (b : Bounds) (env : Machine.Env) (old : Nat) (ys : List Cell) :
    Except Status (List Cell) :=
  if ys.length ≤ old then .ok ys
  else if b.data.toNat < ys.length then .error .dataLimit
  else if env.need ys.length then .ok ys
  else .error .allocation

def dataStep (b : Bounds) (env : Machine.Env) (a : Action) (xs : List Cell) :
    Except Status (List Cell) :=
  calculate a.op a.imm xs >>= checkGrowth b env xs.length

/-- Advance on success. Preserve the entire failing instruction for retry. -/
def applyResult (t : Machine.State) : Except Status (List Cell) → Machine.State × Status
  | .ok xs => (t.next xs, .ok)
  | .error e => (t, e)

/-- Source execution has no addresses, code layout or saved PCs. -/
structure State where
  current : Cont
  data : List Cell := []
  saved : List Cont := []
  deriving Repr, DecidableEq

def Block.enter (body : Block) (xs : List Cell := []) : State := ⟨body.start .ret, xs, []⟩

inductive Signal
  | done (result : State × Status)
  | external (request : Machine.Request) (next : Cont)
  deriving Repr, DecidableEq

def State.commit (s : State) (req : Machine.Request) (next : Cont) (out : List Cell) : State :=
  {s with current := next, data := out.reverse ++ req.rest}

/-- Preflight uses the shared word ABI and sees only the data stack.
A provider request is observable before any reply or source commit. -/
def openStep (p : Program) (b : Bounds) (env : Machine.Env) (s : State) : Signal :=
  match s.current.view with
  | .ret => match s.saved with
    | [] => .done (s, .halt)
    | k :: ks => .done (⟨k, s.data, ks⟩, .ok)
  | .act a k =>
    if a.op = .builtin then
      match Machine.preflight b env { data := s.data } a.imm with
      | .error e => .done (s, e)
      | .ok req => .external req k
    else
      match dataStep b env a s.data with
      | .error e => .done (s, e)
      | .ok xs => .done (⟨k, xs, s.saved⟩, .ok)
  | .call id k =>
    match p.blocks[id]? with
    | none => .done (s, .badPC)
    | some (_, body) =>
      if b.returns.toNat ≤ s.saved.length then .done (s, .returnLimit)
      else if env.need (s.saved.length + 1) then
        .done (⟨body.start .ret, s.data, k :: s.saved⟩, .ok)
      else .done (s, .allocation)
  | .choose y n => match s.data with
    | [] => .done (s, .underflow)
    | x :: xs => .done (⟨if x ≠ 0 then y else n, xs, s.saved⟩, .ok)
  | .jump k => .done ({s with current := k}, .ok)

def step (p : Program) (b : Bounds) (env : Machine.Env) (s : State) : State × Status :=
  match openStep p b env s with
  | .done r => r
  | .external req k => (s.commit req k (env.invoke req.id req.args req.outputs).val, .ok)

/-- Suspend with the exact source continuation when fuel runs out. -/
def run (p : Program) (b : Bounds) (env : Machine.Env) : Nat → State → State × Status
  | 0, s => (s, .ok)
  | n+1, s =>
    let (t, status) := step p b env s
    if status = .ok then run p b env n t else (t, status)

/-- Both live and saved continuations point into the same resident code. -/
structure Related (r : Resident) (s : State) (t : Machine.State) : Prop where
  code : t.code = r.code
  data : s.data = t.data
  current : Located r s.current t.pc.toNat
  saved : List.Forall₂ (fun k (pc : Cell) => Located r k pc.toNat) s.saved t.ret

def Agree (r : Resident) (a : State × Status) (b : Machine.State × Status) : Prop :=
  a.2 = b.2 ∧ Related r a.1 b.1

/-- Equal status and related successors, or the same provider request and
related continuations for every possible result list. -/
def OpenAgree (r : Resident) (s : State) (t : Machine.State) : Signal → Machine.Action → Prop
  | .done a, .done b => Agree r a b
  | .external req k, .external req' =>
    req = req' ∧ ∀ out, Related r (s.commit req k out) (Machine.commit t req' out)
  | _, _ => False

/-- Append until the first refusal, with a fresh allocation observation
before each attempt. This works on initial programs as well as suffixes. -/
def load (b : Bounds) (env : Machine.State → Machine.Env) (t : Machine.State) :
    List InstrPair → Machine.State × Status
  | [] => (t, .ok)
  | w :: ws =>
    let (u, status) := Machine.append b (env t) t w
    if status = .ok then load b env u ws else (u, status)

/-- A failed batch is not atomic. Only its accepted prefix was added.
All other logical state, including suspended returns, survives either way. -/
def LoadResult (t : Machine.State) (ws : List InstrPair) (res : Machine.State × Status) : Prop :=
  res = ({ t with code := t.code ++ ws }, .ok) ∨
  ∃ done w rest, ws = done ++ w :: rest ∧
    res.1 = { t with code := t.code ++ done } ∧
    (res.2 = .codeLimit ∨ res.2 = .allocation)

end Silmaril.Wasm.Execution.ForthEngine.Source
