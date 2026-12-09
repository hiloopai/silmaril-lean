module

public import Silmaril.Machine.BPF.ISA.Decode
import Silmaril.Proofs.Machine.BPF.ISA.Wire

public section
namespace Silmaril.Proofs.Machine.BPF.ISA.Extended
open Silmaril.Machine.BPF.ISA Silmaril.Machine.BPF.ISA.Extended Dispatch

private theorem alu_inverse (w : Width) (op : Alu) (d : Reg) (s : Source) :
    candidate (Core.alu w op d s).encode = some (.core (.alu w op d s)) := by
  cases w <;> cases op <;> cases s <;>
    simp [Core.encode, binary, Width.aluClass, Alu.code, Alu.off, candidate, alu, aluOf, source]

private theorem jump_inverse (w : Width) (op : Cond) (d : Reg) (s : Source) (o : Off) :
    candidate (Core.jump w op d s o).encode = some (.core (.jump w op d s o)) := by
  cases w <;> cases op <;> cases s <;>
    simp [Core.encode, binary, Width.jumpClass, Cond.code, candidate, jump, condOf, source]

private theorem atomic_inverse (w : Width) (op : Atomic) (b s : Reg) (o : Off) :
    candidate (Core.atomic w op b s o).encode = some (.core (.atomic w op b s o)) := by
  cases w <;> cases op <;> (try rename_i f; cases f) <;>
    simp +decide [candidate, Core.encode, Atomic.code, memory, atomicOf]

theorem candidate_core (i : Core) : candidate i.encode = some (.core i) := by
  cases i with
  | alu => apply alu_inverse
  | jump => apply jump_inverse
  | atomic => apply atomic_inverse
  | neg w _ =>
    cases w <;>
      simp +decide [candidate, Core.encode, Width.aluClass, alu]
  | movsx w z _ _ =>
    cases w <;> cases z <;>
      simp +decide [candidate, Core.encode, Width.aluClass, sxBits, alu, sxOf]
  | swap op w _ =>
    cases op <;> cases w <;>
      simp +decide [candidate, Core.encode, Swap.code, SwapWidth.bits, alu, swapOf]
  | load z | loadSigned z | loadAbs z | loadInd z =>
    cases z <;>
      simp +decide [candidate, Core.encode, sizeCode, smallCode, memory, sizeFrom, smallOf]
  | store z _ _ s =>
    cases z <;> cases s <;>
      simp +decide [candidate, Core.encode, sizeCode, memory, sizeFrom]
  | wide d v =>
    cases v with
    | literal x =>
      change some (Insn.core (.wide d (.literal (Wire.join .little (Wire.split .little 32 x))))) = _
      rw [join_split]
    | _ => rfl
  | _ =>
    simp +decide [candidate, Core.encode, jump]

theorem candidate_encode (i : Concrete) : candidate (encode i) = some i := by
  cases i with
  | core i => exact candidate_core i
  | _ =>
    simp +decide [candidate, encode, encodeWith, jump]

theorem decode_iff (p : Profile) (f : Features) (rs : List Raw) (i : Concrete) :
    decode p f rs = some i ↔ wellFormed p f i ∧ encode i = rs := by
  constructor
  · simp [decode, Option.bind_eq_some_iff]
  · rintro ⟨h, rfl⟩
    simp [decode, candidate_encode, h]

end Silmaril.Proofs.Machine.BPF.ISA.Extended
