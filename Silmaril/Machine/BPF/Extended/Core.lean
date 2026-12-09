module

public import Silmaril.Machine.BPF.Extended.State

/-! One core instruction. All operands are read before the result is
committed. A failed check leaves the entire pre-state observable. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {σ : Type}

def enter (s : State σ) (rel : Imm) : Check (State σ) := do
  let depth := s.callers.length + 1
  if depth ≥ maxFrames then throw (.ub .callDepth)
  let callee := s.withMemory (s.world.memory.frame depth .uninit)
  return { callee with
    pc := s.pc + 1 + rel.toInt
    regs := s.regs.callee depth
    callers := ⟨s.pc + 1, s.regs⟩ :: s.callers }

def leave (s : State σ) (value : Word) : StepResult σ :=
  match s.callers with
  | [] => .stop (.exit value) s
  | f :: fs =>
    let caller := s.withMemory (s.world.memory.frame (fs.length + 1) .unmapped)
    .next { caller with pc := f.returnPC, regs := f.saved.returned value, callers := fs }

def address (rs : Registers) (base : Reg) (off : Off) : Check Word := do
  return (← rs.get base) + off.signExtend 64

def atomic (cfg : Config) (w : Width) (op : Atomic) (base src : Reg) (off : Off)
    (s : State σ) : Check (State σ) := do
  let size := match w with | .w32 => Size.w | .w64 => Size.dw
  let addr ← address s.regs base off
  let value ← s.regs.get src
  let expected ← (if op = .cmpxchg then s.regs.get 0 else pure 0)
  let old ← s.world.memory.load cfg.host true size addr
  let (replacement, dst) := atomicUpdate w op src old value expected
  let mem ← s.world.memory.store cfg.host true size addr replacement
  let t := s.withMemory mem
  match dst with
  | none => return t
  | some r => t.write r old

/-- Linux-style legacy packet profile. The packet is supplied directly.
An invalid access is equivalent to returning zero from the current frame. -/
def packetLoad (s : State σ) (size : SmallSize) (off : Imm) : StepResult σ :=
  let v := if off.toInt < 0 then none else
    readWord .big (bytes (small size)) (fun i => s.world.packet[off.toNat + i]?)
  match v with
  | some x => .next { s with pc := s.pc + 1, regs := s.regs.returned x }
  | none => leave { s with regs := s.regs.returned 0 } 0

def execCore (cfg : Config) (i : Core) (s : State σ) : Check (StepResult σ) := do
  let next := { s with pc := s.pc + 1 }
  match i with
  | .alu w op dst src =>
    let x ← (if op = .mov then pure 0 else s.regs.get dst)
    let y ← s.regs.source src
    return .next (← next.write dst (alu w op x y))
  | .neg w dst =>
    return .next (← next.write dst (alu w .sub 0 (← s.regs.get dst)))
  | .movsx w size dst src =>
    if w = .w32 ∧ size = .w then throw (.rejected .movsxWidth)
    return .next (← next.write dst (movsx w size (← s.regs.get src)))
  | .swap op width dst =>
    return .next (← next.write dst (swap cfg.host op width (← s.regs.get dst)))
  | .ja off => return .next { next with pc := next.pc + off.toInt }
  | .ja32 imm => return .next { next with pc := next.pc + imm.toInt }
  | .jump w op dst src off =>
    let taken := compare w op (← s.regs.get dst) (← s.regs.source src)
    return .next (if taken then { next with pc := next.pc + off.toInt } else next)
  | .localCall rel => return .next (← enter s rel)
  | .exit => return leave s (← s.regs.get 0)
  | .load size dst base off =>
    let addr ← address s.regs base off
    let x ← s.world.memory.load cfg.host cfg.aligned size addr
    return .next (← next.write dst x)
  | .loadSigned size dst base off =>
    let addr ← address s.regs base off
    let x ← s.world.memory.load cfg.host cfg.aligned (small size) addr
    return .next (← next.write dst (movsx .w64 size x))
  | .store size base off src =>
    let addr ← address s.regs base off
    let mem ← s.world.memory.store cfg.host cfg.aligned size addr (← s.regs.source src)
    return .next (next.withMemory mem)
  | .atomic w op base src off => return .next (← atomic cfg w op base src off next)
  | .wide dst v =>
    let some x := resolve cfg s.pc v | throw (.rejected .relocation)
    let t ← s.write dst x
    return .next { t with pc := s.pc + 2 }
  | .loadAbs size imm => return packetLoad s size imm
  | .loadInd size src imm =>
    return packetLoad s size ((← s.regs.get src).setWidth 32 + imm)

def coreStep (cfg : Config) (i : Core) (s : State σ) : StepResult σ :=
  match execCore cfg i s with
  | .ok t => t
  | .error e => .stop (.fault e) s

end Silmaril.Machine.BPF.Extended
