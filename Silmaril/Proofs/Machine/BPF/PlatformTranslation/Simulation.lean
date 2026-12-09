module

public import Silmaril.Proofs.Machine.BPF.PlatformTranslation.Path

@[expose] public section
namespace Silmaril.Proofs.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF.Extended
open Silmaril.Machine.BPF.Translation (Agrees Data widen mov)
variable {σ α β : Type}

def Simulates (cfg : Config) (e : Classic.Env) (s : Classic.State) (t : State σ)
    (d : Nat → Nat) (i : ISA.Classic.Insn) : Prop :=
  let b := lower s.pc d i
  ∃ path : List Nat, path.length ≤ 8 ∧ Visits cfg e t.pc b
    (Agrees cfg e s.pc (t.pc + b.length) d (Classic.execute e s i)) path (.next t)

theorem tag_roundtrip (op : Read) : Read.ofTag? (op.tag.setWidth 64) = some op := by
  cases op <;> rename_i size <;> cases size <;> rfl

/-- Absolute loads can depend on the instruction index and both registers
but never consult scratch memory. -/
private theorem abs_eq (e : Classic.Env) (s : Classic.State) (size : ISA.SmallSize) (k : ISA.Imm) :
    Classic.absLoad e { a := s.a, x := s.x, pc := s.pc } size k = Classic.absLoad e s size k := by
  unfold Classic.absLoad
  cases Classic.ancillary? k with
  | none => rfl
  | some field => cases field <;> rfl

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

attribute [local simp] Visits edge Agrees Data Classic.execute Classic.writeResult Classic.State.set
  Classic.State.advance coreStep execCore State.write Registers.put Registers.get Registers.source
  Registers.returned lower mov alu aluBits bits widen host request reply read? resume tag_roundtrip

theorem simulate (cfg : Config) (e : Classic.Env) (s : Classic.State) (t : State σ)
    (d : Nat → Nat) (i : ISA.Classic.Insn) (hd : d 0 = 0)
    (hoff : ∀ n b : Nat, b ≤ 1 → (BitVec.ofNat 16 (d n + b)).toInt = ↑(d n + b))
    (hv : Classic.validOperands i) (pc : s.pc < 4096) (h : Data cfg e s t) :
    Simulates cfg e s t d i := by
  cases packet : Translation.usesPacket i
  · have hs : Translation.supported i := by cases i <;> first | rfl | contradiction
    have hf : ∀ size k, i = .loadInd size k → Translation.Flat e := by
      rintro size k rfl
      contradiction
    obtain ⟨path, bound, steps⟩ := Translation.simulate cfg e s t d i hd hoff hv hs hf h
    refine ⟨path, by omega, ?_⟩
    rw [core_lower _ _ i packet, List.length_map]
    exact visits_core steps
  · obtain ⟨ha, hx, hl, hp, hc, he, hm⟩ := h
    simp at ha hx hl hp
    cases i with
    | loadAbs size k =>
      refine ⟨[0,1,2,3,4,5], by decide, ?_⟩
      have idx : ((BitVec.ofNat 32 s.pc).setWidth 64).toNat = s.pc := by
        simp [BitVec.toNat_setWidth]
        omega
      have f3 : (3 : Fin 5).val = 3 := rfl
      have f4 : (4 : Fin 5).val = 4 := rfl
      cases hr : Classic.absLoad e s size k <;> simp [*, abs_eq, Int.add_assoc]
    | loadInd size k =>
      refine ⟨[0,1,2,3], by decide, ?_⟩
      cases hr : Classic.packetLoad e size (k + s.x) <;> simp [*, Int.add_assoc] <;>
        rw (transparency := .default) [hr] <;> simp [*]
    | loadMsh k =>
      refine ⟨[0,1,2,3,4,5,6,7], by decide, ?_⟩
      cases hr : Classic.packetLoad e .b k <;> simp [*, Int.add_assoc, Except.map]
      rfl
    | _ => contradiction

end Silmaril.Proofs.Machine.BPF.PlatformTranslation
