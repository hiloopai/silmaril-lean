module

public import Silmaril.Machine.BPF.SocketBridge.Defs
import Silmaril.Machine.BPF.Classic.Thms

/-! Transport a successful VM run past one extra slot, erasing its unused packet. -/

@[expose] public section
namespace Silmaril.Machine.BPF.SocketBridge.Proofs
open Extended
open ISA.Extended (Core)
open Host (config socketFilter VM Code)

def shift (s : VM) : VM :=
  { s with pc := s.pc + 1, world := { s.world with packet := [] } }

private def FrameOK (s : VM) : Prop :=
  s.regs 10#4 = some (framePointer 0) ∧ s.callers = []

private def InFrame (off : ISA.Off) : Prop :=
  let a := (framePointer 0 + off.signExtend 64).toNat
  frameBase 0 ≤ a ∧ a + 4 ≤ frameBase 1

private theorem scratch (k : ISA.Imm) (hk : k.toNat < 16) :
    InFrame (Translation.scratchOffset k) := by
  simp [InFrame, framePointer, frameBase, frameSize, Translation.scratchOffset, BitVec.toNat_add,
    BitVec.toNat_signExtend, BitVec.toNat_neg, BitVec.msb_eq_decide]
  split <;> omega

/-- The body only branches relatively and uses memory within the first stack frame. -/
private def Internal : Core → Prop
  | .alu .. | .neg .. | .ja .. | .jump .. | .exit => True
  | .load .w _ base off | .store .w base off _ => base = 10 ∧ InFrame off
  | _ => False

private theorem internal_lower (d : Nat → Nat) (i : ISA.Classic.Insn)
    (hn : Translation.usesPacket i = false) (hv : Classic.validOperands i) :
    ∀ j ∈ Translation.lower d i, Internal j := by
  cases i <;> simp [Translation.usesPacket] at hn
  all_goals simp [Translation.lower, Translation.mov] <;> try trivial
  case loadMem | store => exact ⟨rfl, scratch _ (by simpa [Classic.validOperands] using hv)⟩
  case alu => split <;> simp <;> trivial

private theorem internal_blocks (p : List ISA.Classic.Insn)
    (hp : ∀ i ∈ p, Translation.usesPacket i = false ∧ Classic.validOperands i) :
    ∀ j ∈ (Translation.blocks p).flatten, Internal j := by
  induction p with
  | nil => simp [Translation.blocks]
  | cons i is ih =>
    obtain ⟨hn, hv⟩ := hp i (by simp)
    intro j hj
    simp only [Translation.blocks, List.flatten_cons, List.mem_append] at hj
    rcases hj with h | h
    · exact internal_lower _ i hn hv j h
    · exact ih (fun k hk => hp k (by simp [hk])) j h

private theorem internal_emit (p : List ISA.Classic.Insn)
    (hn : p.any Translation.usesPacket = false) (hv : Classic.verify p.toArray) :
    ∀ j ∈ (Translation.emit p : Code), ∃ i, j = .core i ∧ Internal i := by
  have hp : ∀ i ∈ p, Translation.usesPacket i = false ∧ Classic.validOperands i := by
    intro i hi
    obtain ⟨ms, ha, _⟩ := Classic.verify_ready hv
    obtain ⟨n, lt, eq⟩ := List.getElem_of_mem hi
    have h := (Classic.analyze_at ha n (by simpa using lt)).1
    exact ⟨by simpa using List.any_eq_false.mp hn i hi, by simpa [eq] using h⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  refine ⟨i, rfl, ?_⟩
  rcases List.mem_append.mp hi with h | h
  · simp [Translation.prologue] at h
    rcases h with rfl | rfl | rfl <;> trivial
  · exact internal_blocks p hp i h

private theorem stack_silent (s t : VM) (m : Programs.Store) (dst : Option ISA.Reg)
    (hf : FrameOK s) (off : ISA.Off) (ho : InFrame off) :
    Host.memoryEvents? socketFilter.profile m s t .w 10 off dst false = some [] := by
  have ha : address s.regs 10#4 off = .ok (framePointer 0 + off.signExtend 64) := by
    simp [address, Registers.get, hf.1]
    rfl
  have hb := Nat.le_trans ho.2 (show frameBase 1 ≤ frameBase maxFrames by decide)
  simp [Host.memoryEvents?, ha, Except.toOption, -BitVec.toNat_add, bytes, ho.1, hb]

private theorem silent (i : Core) (hi : Internal i) (s t : VM) (m : Programs.Store)
    (hf : FrameOK s) : Host.events? socketFilter m s t (.core i) = some [] := by
  cases i <;> try contradiction
  all_goals simp only [Host.events?]
  case load size dst base off =>
    cases size <;> try contradiction
    obtain ⟨rfl, hb⟩ := hi
    exact stack_silent s t m _ hf off hb
  case store size base off src =>
    cases size <;> try contradiction
    obtain ⟨rfl, hb⟩ := hi
    exact stack_silent s t m _ hf off hb

private def move : StepResult Unit → StepResult Unit
  | .next s => .next (shift s)
  | .stop why s => .stop why (shift s)

/-- No internal step inspects packet data or an absolute code address.
Even a failed operand check commutes with the shift. -/
private theorem move_step (i : Core) (hi : Internal i) (s : VM) (hf : FrameOK s) :
    coreStep config i (shift s) = move (coreStep config i s) ∧
    FrameOK (coreStep config i s).state := by
  cases i <;> try contradiction
  all_goals simp only [coreStep, execCore, shift, State.write, State.withMemory, leave, hf.2,
    bind, Except.bind, pure, Except.pure]
  case' alu w op dst src =>
    cases (if op = .mov then Except.ok (0 : Word) else s.regs.get dst) <;>
      cases s.regs.source src
  case' neg w dst => cases s.regs.get dst
  case' jump w op dst src off => cases s.regs.get dst <;> cases s.regs.source src
  case' exit => cases s.regs.get 0
  case' load size dst base off =>
    cases address s.regs base off
    case' ok a => dsimp only; cases s.world.memory.load config.host config.aligned size a
  case' store size base off src =>
    cases address s.regs base off
    case' ok a =>
      cases s.regs.source src
      case' ok v => dsimp only; cases s.world.memory.store config.host config.aligned size a v
  all_goals try dsimp only
  case' alu.ok.ok | neg.ok | load.ok.ok =>
    by_cases hw : dst.toNat ≥ 10 <;> simp only [hw, ↓reduceIte]
  case' jump.ok.ok => split
  all_goals simp [move, shift, StepResult.state, FrameOK, Registers.put, hf.1, hf.2]
  all_goals grind

private theorem fetched {q : Code} {pc : Int} {i : ISA.Extended.Concrete}
    (h : fetch q pc = some i) : 0 ≤ pc ∧ i ∈ q := by
  induction q generalizing pc with
  | nil => simp [fetch] at h
  | cons j q ih =>
    rw [fetch] at h
    split at h
    · simp_all
    · split at h
      · contradiction
      · exact ⟨by omega, List.mem_cons_of_mem _ (ih h).2⟩

private theorem socket_exit (v : ISA.Imm) :
    socketFilter.profile.hook.exit? (UInt64.ofBitVec (v.setWidth 64)) = some (verdict v) := by
  have h : (v.setWidth 64).setWidth 32 = v := by simp
  change some (verdict ((v.setWidth 64).setWidth 32)) = _
  rw [h]

/-- Follow the original run one fetched instruction at a time. A successful
exit excludes bad PCs, so the shifted PC cannot reenter the prefix. -/
private theorem transport (q : Code) (hq : ∀ j ∈ q, ∃ i, j = .core i ∧ Internal i)
    (host : Programs.State UInt32) (v : ISA.Imm) (fuel : Nat) (s : VM) (hf : FrameOK s)
    (hr : (run config q noCalls fuel s).reason? = some (.exit (v.setWidth 64))) :
    ∃ t, Host.loop socketFilter (readLength :: q) fuel (shift s) host =
      .ok ⟨t, host, [], v.setWidth 64, verdict v⟩ := by
  induction fuel generalizing s with
  | zero => cases hr
  | succ n ih =>
    cases hj : fetch q s.pc with
    | none => simp [run, step, dispatch, hj, RunResult.reason?] at hr
    | some j =>
      obtain ⟨hp, hm⟩ := fetched hj
      obtain ⟨i, rfl, hi⟩ := hq j hm
      have ht : fetch (readLength :: q) (shift s).pc = some (.core i) := by
        rw [fetch]
        change (if s.pc + 1 = 0 then _ else if s.pc + 1 < 1 then _ else _) = _
        simp [show s.pc + 1 ≠ 0 by omega, show ¬s.pc + 1 < 1 by omega,
          shift, readLength, ISA.Extended.Insn.slots, hj]
      obtain ⟨hmv, hframe⟩ := move_step i hi s hf
      rw [run] at hr
      simp only [step, dispatch, hj] at hr
      rw [Host.loop]
      simp only [step, dispatch, ht, hmv]
      cases hs : coreStep config i s with
      | stop why u =>
        simp [hs, RunResult.reason?] at hr
        subst why
        exact ⟨shift u, by simp only [move, socket_exit]⟩
      | next u =>
        rw [hs] at hr hframe
        obtain ⟨t, he⟩ := ih u hframe hr
        have ha : Host.advance? socketFilter (readLength :: q) (shift s) (shift u) host =
            some ([], host) := by
          simp [Host.advance?, ht, silent i hi (shift s) (shift u) host.ctx hf, Programs.replay?]
        exact ⟨t, by simp only [move, ha, he, List.nil_append]⟩

theorem body (p : List ISA.Classic.Insn) (hn : p.any Translation.usesPacket = false)
    (hv : Classic.verify p.toArray) (e : Classic.Env) (w : World Unit)
    (host : Programs.State UInt32) (v : ISA.Imm) (fuel : Nat)
    (hr : (run config (Translation.emit p : Code) noCalls fuel (Translation.entry e w)).reason? =
      some (.exit (v.setWidth 64))) :
    ∃ t, Host.loop socketFilter (readLength :: Translation.emit p) fuel
      (shift (Translation.entry e w)) host = .ok ⟨t, host, [], v.setWidth 64, verdict v⟩ :=
  transport _ (internal_emit p hn hv) host v fuel _ ⟨rfl, rfl⟩ hr

end Silmaril.Machine.BPF.SocketBridge.Proofs
