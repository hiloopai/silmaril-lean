module

public import Silmaril.Machine.BPF.Tail.Defs
import Silmaril.Proofs.Machine.BPF.Tail.Execution

/-! Dispatch, frame visibility and invariants of the Linux tail-call profiles. -/

public section
namespace Silmaril.Machine.BPF.Tail
open ISA (Imm)
open ISA.Extended (KfuncId)
open Extended (State)
variable {n : Nat} {σ : Type} {p : Platform n σ} {c : Cursor n} {s : State σ}
  {a : ProgArray n} {index : Imm} {choose : Extended.Oracle Imm KfuncId σ}
  {env : Extended.Environment Imm KfuncId σ} {d : Extended.Driver Imm KfuncId σ}

/-! ### Dispatch and the helper contract -/

theorem helper_name : Programs.helperName? helperId.toNat = some "tail_call" := by decide

theorem step_tail (h : Extended.fetch (p.image c.active).code s.pc = some (.helper helperId)) :
    step p choose c s = tailCall p c s := by
  simp [step, Extended.dispatch, Extended.request, h]

theorem step_ordinary (h : Extended.fetch (p.image c.active).code s.pc ≠ some (.helper helperId)) :
    step p choose c s =
      (c, Extended.step (p.image c.active).config (p.image c.active).code choose s) :=
  Proofs.Machine.BPF.Tail.step_ordinary h

theorem arguments_ok (h : arguments p c s = .ok (a, index)) :
    s.regs 1 = some p.ctx ∧ s.callers = [] ∧ a.owner = (p.image c.active).owner ∧
    p.admit c.active s = true ∧
    ∃ handle i, s.regs 2 = some handle ∧ p.arrays handle = some a ∧
      s.regs 3 = some i ∧ i.setWidth 32 = index :=
  Proofs.Machine.BPF.Tail.arguments_ok h

theorem tailCall_miss (args : arguments p c s = .ok (a, index))
    (blocked : a.capacity.toNat ≤ index.toNat ∨ limit ≤ c.charged) :
    tailCall p c s = (c, .next (fallthrough s)) := by
  have h : ¬ (index.toNat < a.capacity.toNat ∧ c.charged < limit) := by omega
  simp [tailCall, args, probe, h]

theorem tailCall_empty (args : arguments p c s = .ok (a, index))
    (inside : index.toNat < a.capacity.toNat) (room : c.charged < limit)
    (empty : a.slot ⟨index.toNat, inside⟩ = none) :
    tailCall p c s =
      ((if a.owner.engine = .interpreter then { c with charged := c.charged + 1 } else c),
        .next (fallthrough s)) := by
  simp [tailCall, args, probe, inside, room, empty]

theorem tailCall_transfer {dst : Fin n} (args : arguments p c s = .ok (a, index))
    (inside : index.toNat < a.capacity.toNat) (room : c.charged < limit)
    (hit : a.slot ⟨index.toNat, inside⟩ = some dst) (compatible : (p.image dst).owner = a.owner) :
    tailCall p c s =
      (⟨dst, c.charged + 1, c.jumps + 1⟩, .next (Extended.initial s.world p.ctx)) := by
  simp [tailCall, args, probe, inside, room, hit, compatible]

theorem fallthrough_regs (r : ISA.Reg) :
    (fallthrough s).regs r = if r.toNat ≤ 5 then none else s.regs r := rfl

theorem fallthrough_frame :
    (fallthrough s).pc = s.pc + 1 ∧ (fallthrough s).world = s.world ∧
      (fallthrough s).callers = s.callers := ⟨rfl, rfl, rfl⟩

/-- The target observes only the context and the first frame pointer. -/
theorem entry_regs (r : ISA.Reg) :
    (Extended.initial s.world p.ctx).regs r =
      if r = 1 then some p.ctx else if r = 10 then some (Extended.framePointer 0) else none := by
  simp [Extended.initial, Extended.Registers.put, Extended.Registers.callee]

theorem entry_world :
    let t := Extended.initial s.world p.ctx
    t.pc = 0 ∧ t.callers = [] ∧ t.world.packet = s.world.packet ∧
      t.world.shared = s.world.shared := ⟨rfl, rfl, rfl, rfl⟩

theorem entry_frame (offset : Nat) (h : offset < Extended.frameSize) :
    (Extended.initial s.world p.ctx).world.memory (Extended.frameBase 0 + offset) = .uninit := by
  simp [Extended.initial, Extended.Memory.frame, Extended.Memory.replace, h]

theorem entry_memory (addr : Nat) (h : addr < Extended.frameBase 0 ∨
    Extended.frameBase 0 + Extended.maxFrames * Extended.frameSize ≤ addr) :
    (Extended.initial s.world p.ctx).world.memory addr = s.world.memory addr := by
  simp only [Extended.initial, Extended.Memory.frame, Extended.Memory.replace, Extended.maxFrames] at *
  split <;> (first | omega | split <;> first | omega | rfl)

/-! ### Whole-chain guarantees -/

theorem step_effect :
    let edge := step p choose c s
    edge.1 = c ∨ (c.charged < limit ∧
      (edge = ({ c with charged := c.charged + 1 }, .next (fallthrough s)) ∨
       ∃ dst, (p.image dst).owner = (p.image c.active).owner ∧
         edge = (⟨dst, c.charged + 1, c.jumps + 1⟩, .next (Extended.initial s.world p.ctx)))) :=
  Proofs.Machine.BPF.Tail.step_effect

theorem step_bounded (h : c.Bounded) : (step p choose c s).1.Bounded :=
  Proofs.Machine.BPF.Tail.step_bounded h

theorem run_bounded (fuel : Nat) (h : c.Bounded) : (run p d fuel c s).1.Bounded :=
  Proofs.Machine.BPF.Tail.run_bounded fuel h

theorem invoke_bound (fuel : Nat) (entry : Fin n) (world : Extended.World σ) :
    (invoke p d fuel entry world).1.jumps ≤ 33 := by
  have h := run_bounded (p := p) (d := d) (c := { active := entry })
    (s := Extended.initial world p.ctx) fuel ⟨Nat.le_refl 0, Nat.zero_le _⟩
  exact Nat.le_trans h.1 h.2

theorem Run_bounded {fuel : Nat} {r : Cursor n × Extended.RunResult σ}
    (h : c.Bounded) (path : Run p env fuel c s r) : r.1.Bounded := by
  obtain ⟨d, _, rfl⟩ := path
  exact run_bounded fuel h

theorem step_owner : (p.image (step p choose c s).1.active).owner = (p.image c.active).owner :=
  Proofs.Machine.BPF.Tail.step_owner

theorem run_owner (fuel : Nat) :
    (p.image (run p d fuel c s).1.active).owner = (p.image c.active).owner :=
  Proofs.Machine.BPF.Tail.run_owner fuel

/-- Only the active image must lack helper 12. Other images are unrestricted. -/
theorem run_no_tail (fuel : Nat) (h : .helper helperId ∉ (p.image c.active).code) :
    run p d fuel c s = (c, Extended.run (p.image c.active).config (p.image c.active).code d fuel s) :=
  Proofs.Machine.BPF.Tail.run_no_tail fuel h

theorem Run_no_tail (fuel : Nat) (h : .helper helperId ∉ (p.image c.active).code)
    (c' : Cursor n) (r : Extended.RunResult σ) :
    Run p env fuel c s (c', r) ↔
      c = c' ∧ Extended.Run (p.image c.active).config (p.image c.active).code env fuel s r :=
  Proofs.Machine.BPF.Tail.Run_no_tail fuel h c' r

end Silmaril.Machine.BPF.Tail
