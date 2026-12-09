module

public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Linux.Wire

/-! Sequential execution with an optional arena and Linux's non-timed
may_goto counter. The counter is private to each invocation of a subprogram. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Linux
open ISA (Size Reg Off Imm Byte)
open Extended (Word State StepResult RunResult Config Driver Oracle)
variable {H K σ : Type}

/-- x86-64 user pointer convention. Only the high half of user_vm_start is used. -/
structure Arena where
  userHi : Imm
  noUserConv : Bool := false

def Arena.cast (a : Arena) (dir : Direction) (x : Word) : Word :=
  let lo := x.setWidth 32
  if dir = .toArena ∨ a.noUserConv ∨ lo = 0 then lo.setWidth 64
  else a.userHi ++ lo

structure Platform where
  /-- BITS_PER_LONG = 64 is required for DW acquire/release. -/
  long64 : Bool := true
  arena : Option Arena := none

inductive Reject where
  | encoding | needsLong64 | missingArena
  deriving DecidableEq, Repr

def maxLoops : Nat := 8 * 1024 * 1024

/-- Private counters, innermost caller first. Start with `{}` at depth zero. -/
structure Budget where
  remaining : Nat := maxLoops
  saved : List Nat := []
  deriving DecidableEq, Repr

/-- Synchronize on frame changes, including implicit returns from packet loads.
A fresh call starts with a full budget even if the same depth was used before. -/
def Budget.sync (b : Budget) (before after : Nat) : Budget :=
  if before < after then ⟨maxLoops, b.remaining :: b.saved⟩
  else if after < before then ⟨b.saved.headD maxLoops, b.saved.drop 1⟩
  else b

/-- Adopt Linux's removal of may_goto +0. For other offsets, zero is sticky. -/
def branch (pc : Int) (off : Off) (b : Budget) : Int × Budget :=
  if off = 0 then (pc + 1, b)
  else if b.remaining = 0 then (pc + 1 + off.toInt, b)
  else (pc + 1, { b with remaining := b.remaining - 1 })

/-- Keep platform/codec rejection distinct from VM faults, and expose the
budget on suspension. Rejection retains the state at the failing check. -/
structure Outcome (σ α : Type) where
  result : Except (Reject × State σ) α
  budget : Budget

def castStep (a : Arena) (dir : Direction) (dst src : Reg) (s : State σ) : StepResult σ :=
  let write := do
    let v ← s.regs.get src
    s.write dst (a.cast dir v)
  match write with
  | .ok t => .next { t with pc := s.pc + 1 }
  | .error e => .stop (.fault e) s

/-- An atomic access is one naturally aligned VM transition without interference. -/
def extraStep (cfg : Config) (plat : Platform) (i : Extra) (s : State σ) (b : Budget) :
    Outcome σ (StepResult σ) :=
  let access (z : Size) (op : ISA.Extended.Core) :=
    if z = .dw ∧ !plat.long64 then ⟨.error (.needsLong64, s), b⟩
    else ⟨.ok (Extended.coreStep { cfg with aligned := true } op s), b⟩
  match i with
  | .acquire z dst base off => access z (.load z dst base off)
  | .release z base src off => access z (.store z base off (.reg src))
  | .cast dir dst src =>
    match plat.arena with
    | none => ⟨.error (.missingArena, s), b⟩
    | some a => ⟨.ok (castStep a dir dst src s), b⟩
  | .mayGoto off =>
    let (pc, b') := branch s.pc off b
    ⟨.ok (.next { s with pc }), b'⟩

def fetch : Program H K → Int → Option (Insn H K)
  | [], _ => none
  | i :: is, pc =>
    if pc = 0 then some i
    else if pc < i.slots then none
    else fetch is (pc - i.slots)

def step (cfg : Config) (plat : Platform) (p : Program H K) (choose : Oracle H K σ)
    (s : State σ) (b : Budget) : Outcome σ (StepResult σ) :=
  match fetch p s.pc with
  | none => ⟨.ok (.stop (.fault (.ub .badPC)) s), b⟩
  | some (.extra i) => extraStep cfg plat i s b
  | some (.base (.core i)) =>
    let r := Extended.coreStep cfg i s
    ⟨.ok r, b.sync s.callers.length r.state.callers.length⟩
  | some (.base (.helper id)) => ⟨.ok (Extended.resume s (choose (Extended.request (.inl id) s))), b⟩
  | some (.base (.kfunc id)) => ⟨.ok (Extended.resume s (choose (Extended.request (.inr id) s))), b⟩

def run (cfg : Config) (plat : Platform) (p : Program H K) (d : Driver H K σ) :
    Nat → State σ → Budget → Outcome σ (RunResult σ)
  | 0, s, b => ⟨.ok (.exhausted s), b⟩
  | n + 1, s, b =>
    let edge := step cfg plat p (d 0) s b
    match edge.result with
    | .error e => ⟨.error e, edge.budget⟩
    | .ok (.stop why t) => ⟨.ok (.stop why t), edge.budget⟩
    | .ok (.next t) => run cfg plat p d.tail n t edge.budget

/-- Structural rejection precedes execution. Platform checks are dynamic. -/
def runBytes (cfg : Config) (plat : Platform) (f : ISA.Extended.Features) (bs : List Byte)
    (d : Driver Imm ISA.Extended.KfuncId σ) (fuel : Nat) (s : State σ) (b : Budget) :
    Outcome σ (RunResult σ) :=
  match fromBytes cfg.host f bs with
  | none => ⟨.error (.encoding, s), b⟩
  | some p => run cfg plat p d fuel s b

end Silmaril.Machine.BPF.Linux
