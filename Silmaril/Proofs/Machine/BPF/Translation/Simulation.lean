module

public import Silmaril.Proofs.Machine.BPF.Translation.Path
public import Silmaril.Proofs.Machine.BPF.Translation.Packet

@[expose] public section
namespace Silmaril.Proofs.Machine.BPF.Translation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Translation
open Silmaril.Machine.BPF.Extended

variable {α β σ : Type}

@[local simp] private theorem trunc_imm (k : ISA.Imm) :
    (k.signExtend 64).setWidth 32 = k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getElem_signExtend, hi, show i < 64 by omega]

@[local simp] private theorem bind_ok (v : α) (f : α → Check β) :
    (Except.ok v >>= f) = f v := rfl

@[local simp] private theorem pure_ok (v : α) : (pure v : Check α) = .ok v := rfl

@[local simp] private theorem map_ok (v : α) (f : α → β) :
    (f <$> Except.ok v : Check β) = .ok (f v) := rfl

attribute [local simp] Visits Agrees Data Classic.execute Classic.writeResult Classic.State.set
  Classic.State.get Classic.State.source Classic.State.advance Classic.Halt.value
  coreStep execCore State.write Registers.put Registers.get Registers.source leave
  lower register mov operand alu bits widen

@[local simp] private theorem compare_eq (op : ISA.Classic.Cond) (x y : Word) :
    Extended.compare .w32 (condition op) x y =
      Classic.test op (x.setWidth 32) (y.setWidth 32) := by
  cases op <;> rfl

@[local simp] private theorem arithmetic_ne (op : ISA.Classic.Alu) : arithmetic op ≠ .mov := by
  cases op <;> decide

private theorem alu_eq (op : ISA.Classic.Alu) (a b : ISA.Imm)
    (h : op = .div ∨ op = .mod → b ≠ 0) :
    Classic.alu op a b = .ok (aluBits (arithmetic op) a b) := by
  cases op <;> simp_all [Classic.alu, aluBits, arithmetic]

private theorem packet_step (t : State σ) (size : ISA.SmallSize) (k : ISA.Imm)
    (e : Classic.Env) (hk : k.toInt ≥ 0 ∨ Flat e)
    (he : t.world.packet = e.packet.toList) (hc : t.callers = []) :
    packetLoad t size k =
      match Classic.packetLoad e size k with
      | .ok v => .next { t with pc := t.pc + 1, regs := t.regs.returned (widen v) }
      | .error h => .stop (.exit (widen h.value)) { t with regs := t.regs.returned 0 } := by
  simp only [packetLoad, he, packet_agree e size k hk, Classic.packetLoad]
  cases (Classic.resolveOffset e k).bind (fun i => Classic.readBE e i 0 (Classic.width size)) <;>
    simp [hc]

theorem simulate (cfg : Config) (e : Classic.Env) (s : Classic.State) (t : State σ)
    (d : Nat → Nat) (i : ISA.Classic.Insn) (hd : d 0 = 0)
    (hoff : ∀ n b : Nat, b ≤ 1 → (BitVec.ofNat 16 (d n + b)).toInt = ↑(d n + b))
    (hv : Classic.validOperands i) (hs : supported i)
    (hf : ∀ size k, i = .loadInd size k → Flat e) (h : Data cfg e s t) :
    Simulates cfg e s t d i := by
  obtain ⟨ha, hx, hl, hp, hc, he, hm⟩ := h
  simp at ha hx hl hp
  cases i with
  | loadImm r k =>
    refine ⟨[0], by decide, ?_⟩
    cases r <;> simp [*, aluBits]
  | loadLen r =>
    refine ⟨[0], by decide, ?_⟩
    cases r <;> simp [*, aluBits]
  | neg | tax | txa =>
    refine ⟨[0], by decide, ?_⟩
    simp [*, aluBits] <;> rfl
  | retA =>
    refine ⟨[0], by decide, ?_⟩
    simp [*]
  | retK k =>
    refine ⟨[0,1], by decide, ?_⟩
    simp [*, aluBits]
  | loadMem r k =>
    have hk : k.toNat < 16 := by simpa [Classic.validOperands] using hv
    cases hc' : s.mem k with
    | none => exact ⟨[], by decide, by simp [*]⟩
    | some v =>
      have hw := scratch_load hm cfg.aligned k v hk hc'
      unfold addr widen at hw
      refine ⟨[0], by decide, ?_⟩
      cases r <;> simp [*, address]
  | store r k =>
    have hk : k.toNat < 16 := by simpa [Classic.validOperands] using hv
    obtain ⟨m', hw, hm'⟩ := scratch_store hm cfg.aligned k (s.get r) hk
    unfold addr widen at hw
    refine ⟨[0], by decide, ?_⟩
    cases r <;> simp at hw hm' <;> simp [*, address, State.withMemory] <;> simp [Classic.State.store, hd]
  | ja k =>
    have h₀ := hoff k.toNat 0 (by decide)
    simp only [Nat.add_zero] at h₀
    refine ⟨[0], by decide, ?_⟩
    simp [*]
  | jump op src jt jf =>
    have h₀ := hoff jf.toNat 0 (by decide)
    have h₁ := hoff jt.toNat 1 (by decide)
    simp only [Nat.add_zero] at h₀
    by_cases ht : Classic.test op s.a (s.source src)
    · refine ⟨[0], by decide, ?_⟩
      cases src <;> simp at ht <;> simp [*] <;> omega
    · refine ⟨[0,1], by decide, ?_⟩
      cases src <;> simp at ht <;> simp [*] <;> omega
  | alu op src =>
    by_cases hg : guarded op src
    · have ⟨hop, heq⟩ : (op = .div ∨ op = .mod) ∧ src = .x := by
        simpa [guarded] using hg
      subst src
      by_cases hz : s.x = 0
      · refine ⟨[0,1,2], by decide, ?_⟩
        rcases hop with rfl | rfl <;> simp [*, Extended.compare, Classic.alu, aluBits, Int.add_assoc]
      · refine ⟨[0,3], by decide, ?_⟩
        have eq := alu_eq op s.a s.x (fun _ => hz)
        have hn : (s.x != 0#32) = true := bne_iff_ne.mpr hz
        simp [*, Extended.compare, Int.add_assoc]
        split
        · simp [*, Int.add_assoc]
        · rename_i hn'
          exact (hn' hn).elim
    · have eq := alu_eq op s.a (s.source src) (by
        intro hop
        rcases hop with rfl | rfl <;> cases src <;>
          simp_all [guarded, Classic.validOperands])
      refine ⟨[0], by decide, ?_⟩
      cases src <;> simp at eq <;> simp [*]
  | loadAbs size k =>
    have ⟨hk, hn⟩ : k.toInt ≥ 0 ∧ Classic.ancillary? k = none := by
      simpa [supported] using hs
    have read := packet_step t size k e (.inl hk) he hc
    refine ⟨[0], by decide, ?_⟩
    cases hr : Classic.packetLoad e size k <;> simp [*, Classic.absLoad, Registers.returned]
  | loadInd size k =>
    have read := packet_step t size (k + s.x) e (.inr (hf _ _ rfl)) he hc
    refine ⟨[0], by decide, ?_⟩
    cases hr : Classic.packetLoad e size (k + s.x) <;>
      simp [*, BitVec.add_comm s.x k, Registers.returned]
  | loadMsh k =>
    have hk : k.toInt ≥ 0 := by simpa [supported] using hs
    have read (u : State σ) := packet_step u .b k e (.inl hk)
    refine ⟨[0,1,2,3,4,5], by decide, ?_⟩
    cases hr : Classic.packetLoad e .b k <;>
      simp [*, Registers.returned, aluBits, Int.add_assoc, Except.map]
    rfl

theorem prologue_visits (cfg : Config) (e : Classic.Env) (w : World σ) :
    Visits cfg 0 prologue
      (fun r => ∃ u, r = .next u ∧ u.pc = 3 ∧ Data cfg e {} u)
      [0,1,2] (.next (entry e w)) := by
  have h := scratch_initial { w with packet := e.packet.toList }
    (widen (.ofNat 32 e.packet.size)) cfg.host
  simp [entry, prologue, initial, Registers.callee, aluBits] at h ⊢
  exact h

end Silmaril.Proofs.Machine.BPF.Translation
