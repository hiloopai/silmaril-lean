module

public import Silmaril.Machine.BPF.ISA.Classic

public section
namespace Silmaril.Proofs.Machine.BPF.ISA.Classic
open Silmaril.Machine.BPF.ISA.Classic

theorem loose_encode (i : Insn) : decodeLoose (encode i) = some i := by
  cases i with
  | loadImm r _ | loadLen r | loadMem r _ | store r _ => cases r <;> rfl
  | loadAbs s _ | loadInd s _ => cases s <;> rfl
  | alu op src | jump op src _ _ =>
    cases op <;> cases src <;>
      simp [encode, decodeLoose, stmt, Alu.code, Cond.code, Source.code, Source.value, aluOf, condOf]
  | _ => rfl

theorem decode_iff (r : Raw) (i : Insn) : decode r = some i ↔ encode i = r := by
  constructor
  · simp [decode, Option.bind_eq_some_iff]
  · rintro rfl
    simp [decode, loose_encode]

end Silmaril.Proofs.Machine.BPF.ISA.Classic
