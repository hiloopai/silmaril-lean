module

public import Silmaril.Machine.BPF.Translation.Profile

/-! Boundary invariants and paths for reusing single-block simulation
in other compilers. A path records offsets within the current block. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Translation
open Extended
open ISA.Extended (Core)
variable {σ : Type}

def widen (v : ISA.Imm) : Word := v.setWidth 64

def addr (k : ISA.Imm) : Word := framePointer 0 + (scratchOffset k).signExtend 64

def ScratchMatches (o : ISA.Endian) (m : Memory) (c : Classic.Scratch) : Prop :=
  ∀ k : ISA.Imm, k.toNat < 16 → ∀ i : Nat, i < 4 →
    m ((addr k).toNat + i) = match c k with
      | none => .uninit
      | some v => .rw (byteAt (widen v) (lane o 4 i))

/-- The path names slot offsets inside a block. Each step checks its PC,
then uses the extended VM's actual core transition. -/
def Visits (cfg : Config) (base : Int) (b : List Core) (post : StepResult σ → Prop) :
    List Nat → StepResult σ → Prop
  | [], t => post t
  | _ :: _, .stop why t => post (.stop why t)
  | n :: ns, .next t =>
    t.pc = base + n ∧ match b[n]? with
      | none => False
      | some i => Visits cfg base b post ns (coreStep cfg i t)

/-- Invariant at source instruction boundaries. R8 and caller-saved registers
are deliberately unconstrained. -/
def Data (cfg : Config) (e : Classic.Env) (s : Classic.State) (t : State σ) : Prop :=
  t.regs 0 = some (widen s.a) ∧ t.regs 7 = some (widen s.x) ∧
  t.regs 9 = some (widen (.ofNat 32 e.packet.size)) ∧ t.regs 10 = some (framePointer 0) ∧
  t.callers = [] ∧ t.world.packet = e.packet.toList ∧
  ScratchMatches cfg.host t.world.memory s.mem

def Agrees (cfg : Config) (e : Classic.Env) (pc : Nat) (endPC : Int) (d : Nat → Nat) :
    Classic.Step → StepResult σ → Prop
  | .next s, .next t =>
    pc + 1 ≤ s.pc ∧ t.pc = endPC + d (s.pc - (pc + 1)) ∧ Data cfg e s t
  | .halt h, .stop why _ => why = .exit (widen h.value)
  | .ub _, _ => True
  | _, _ => False

def Simulates (cfg : Config) (e : Classic.Env) (s : Classic.State) (t : State σ)
    (d : Nat → Nat) (i : ISA.Classic.Insn) : Prop :=
  let b := lower d i
  ∃ path : List Nat, path.length ≤ 6 ∧ Visits cfg t.pc b
    (Agrees cfg e s.pc (t.pc + b.length) d (Classic.execute e s i)) path (.next t)

end Silmaril.Machine.BPF.Translation
