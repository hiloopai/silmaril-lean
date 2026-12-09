module

public import Silmaril.Machine.BPF.Extended.Memory

/-! The register convention and the external interface are VM assumptions.
`σ` is arbitrary shared state, e.g. map metadata and an event log. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {H K σ : Type}

abbrev Registers := Reg → Option Word

def Registers.get (rs : Registers) (r : Reg) : Check Word :=
  if r.toNat > 10 then .error (.rejected (.register r))
  else match rs r with
    | some v => .ok v
    | none => .error (.ub (.uninitializedReg r))

def Registers.put (rs : Registers) (r : Reg) (v : Word) : Registers :=
  fun i => if i = r then some v else rs i

def Registers.source (rs : Registers) : Source → Check Word
  | .reg r => rs.get r
  | .imm v => .ok (v.signExtend 64)

/-- Caller-saved R1–R5 become unreadable. R0 receives the result. -/
def Registers.returned (rs : Registers) (value : Word) : Registers :=
  fun i => if i = 0 then some value else if i.toNat ≤ 5 then none else rs i

def Registers.callee (rs : Registers) (depth : Nat) : Registers :=
  fun i => if i = 10 then some (framePointer depth)
    else if 1 ≤ i.toNat ∧ i.toNat ≤ 5 then rs i else none

structure Frame where
  returnPC : Int
  saved : Registers

structure World (σ : Type) where
  memory : Memory := Memory.empty
  packet : List Byte := []
  shared : σ

structure State (σ : Type) where
  /-- Signed index in eight-byte slots. Negative indices never fetch. -/
  pc : Int := 0
  regs : Registers
  callers : List Frame := []
  world : World σ

/-- R1 is the context address. Only it and R10 start initialized.
The reserved stack range shadows any incoming bytes there. -/
def initial (world : World σ) (ctx : Word := 0) : State σ :=
  let m := world.memory.replace (frameBase 0) (maxFrames * frameSize) (fun _ => .unmapped)
  { regs := Registers.put (Registers.callee (fun _ => none) 0) 1 ctx
    world := { world with memory := m.frame 0 .uninit } }

def State.write (s : State σ) (dst : Reg) (v : Word) : Check (State σ) :=
  if dst.toNat ≥ 10 then .error (.rejected (.register dst))
  else .ok { s with regs := s.regs.put dst v }

def State.withMemory (s : State σ) (m : Memory) : State σ :=
  { s with world := { s.world with memory := m } }

inductive Stop where
  | exit (value : Word)
  | fault (reason : Fault)
  deriving DecidableEq, Repr

inductive StepResult (σ : Type) where
  | next (s : State σ)
  | stop (reason : Stop) (s : State σ)

def StepResult.state : StepResult σ → State σ
  | .next s | .stop _ s => s

inductive RunResult (σ : Type) where
  | exhausted (s : State σ)
  | stop (reason : Stop) (s : State σ)

def RunResult.reason? : RunResult σ → Option Stop
  | .exhausted _ => none
  | .stop reason _ => some reason

def RunResult.state : RunResult σ → State σ
  | .exhausted s | .stop _ s => s

/-- The two namespaces stay distinct even if H and K are the same type. -/
structure Request (H K σ : Type) where
  target : Sum H K
  args : Fin 5 → Option Word
  world : World σ

def request (target : Sum H K) (s : State σ) : Request H K σ :=
  ⟨target, fun i => s.regs (.ofNat 4 (1 + i.val)), s.world⟩

inductive Reply (σ : Type) where
  | returned (value : Word) (world : World σ)
  | terminate (value : Word) (world : World σ)
  | fail (reason : Fault)

def resume (s : State σ) : Reply σ → StepResult σ
  | .returned v world =>
    .next { s with pc := s.pc + 1, regs := s.regs.returned v, world }
  | .terminate v world => .stop (.exit v) { s with regs := s.regs.returned v, world }
  | .fail reason => .stop (.fault reason) s

abbrev Environment (H K σ : Type) := Request H K σ → Reply σ → Prop
abbrev Oracle (H K σ : Type) := Request H K σ → Reply σ

/-- A fresh choice at each instruction, indexed by elapsed steps. -/
abbrev Driver (H K σ : Type) := Nat → Oracle H K σ

def noCalls : Driver H K σ := fun _ _ => .fail (.rejected .external)

/-- Static platform addresses. A missing binding rejects the relocation. -/
structure Config where
  host : Endian := .little
  aligned : Bool := false
  mapFd : Imm → Option Word := fun _ => none
  mapIdx : Imm → Option Word := fun _ => none
  mapValue : Word → Option Word := fun _ => none
  variableAddr : Imm → Option Word := fun _ => none
  codeAddr : Int → Option Word := fun _ => none

def resolve (cfg : Config) (pc : Int) : Wide → Option Word
  | .literal v => some v
  | .mapFd fd => cfg.mapFd fd
  | .mapIdx idx => cfg.mapIdx idx
  | .mapValue fd off => do
    let addr ← cfg.mapValue (← cfg.mapFd fd)
    return addr + off.signExtend 64
  | .mapIdxValue idx off => do
    let addr ← cfg.mapValue (← cfg.mapIdx idx)
    return addr + off.signExtend 64
  | .variableAddr id => cfg.variableAddr id
  | .codeAddr rel => cfg.codeAddr (pc + 1 + rel.toInt)

end Silmaril.Machine.BPF.Extended
