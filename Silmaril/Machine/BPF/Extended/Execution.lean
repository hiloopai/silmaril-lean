module

public import Silmaril.Machine.BPF.Extended.Core

/-! Slot-addressed execution. Core transitions are deterministic.
The relational semantics chooses among the allowed replies at each call. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {H K σ : Type}

abbrev Program (H K : Type) := List (Insn H K)

/-- Only the first slot of each instruction is executable. -/
def fetch : Program H K → Int → Option (Insn H K)
  | [], _ => none
  | i :: is, pc =>
    if pc = 0 then some i
    else if pc < i.slots then none
    else fetch is (pc - i.slots)

inductive Action (H K σ : Type) where
  | pure (result : StepResult σ)
  | call (req : Request H K σ)

def dispatch (cfg : Config) (p : Program H K) (s : State σ) : Action H K σ :=
  match fetch p s.pc with
  | none => .pure (.stop (.fault (.ub .badPC)) s)
  | some (.core i) => .pure (coreStep cfg i s)
  | some (.helper id) => .call (request (.inl id) s)
  | some (.kfunc id) => .call (request (.inr id) s)

def step (cfg : Config) (p : Program H K) (choose : Oracle H K σ) (s : State σ) :
    StepResult σ :=
  match dispatch cfg p s with
  | .pure r => r
  | .call req => resume s (choose req)

def Step (cfg : Config) (p : Program H K) (env : Environment H K σ)
    (s : State σ) (r : StepResult σ) : Prop :=
  match dispatch cfg p s with
  | .pure t => r = t
  | .call req => ∃ reply, env req reply ∧ r = resume s reply

def Driver.tail (d : Driver H K σ) : Driver H K σ := fun n => d (n + 1)

/-- Zero fuel observes the current state without fetching. A wide instruction,
like any other instruction, costs one step. -/
def run (cfg : Config) (p : Program H K) (d : Driver H K σ) : Nat → State σ → RunResult σ
  | 0, s => .exhausted s
  | n + 1, s =>
    match step cfg p (d 0) s with
    | .stop why t => .stop why t
    | .next t => run cfg p d.tail n t

inductive Run (cfg : Config) (p : Program H K) (env : Environment H K σ) :
    Nat → State σ → RunResult σ → Prop where
  | exhausted (s) : Run cfg p env 0 s (.exhausted s)
  | stop {n s why t} (edge : Step cfg p env s (.stop why t)) :
      Run cfg p env (n + 1) s (.stop why t)
  | next {n s t r} (edge : Step cfg p env s (.next t)) (rest : Run cfg p env n t r) :
      Run cfg p env (n + 1) s r

/-- Check only replies actually used. Partial and infinite relations are allowed. -/
def Admits (cfg : Config) (p : Program H K) (env : Environment H K σ)
    (choose : Oracle H K σ) (s : State σ) : Prop :=
  match dispatch cfg p s with
  | .pure _ => True
  | .call req => env req (choose req)

def Follows (cfg : Config) (p : Program H K) (env : Environment H K σ)
    (d : Driver H K σ) : Nat → State σ → Prop
  | 0, _ => True
  | n + 1, s => Admits cfg p env (d 0) s ∧
      match step cfg p (d 0) s with
      | .stop .. => True
      | .next t => Follows cfg p env d.tail n t

end Silmaril.Machine.BPF.Extended
