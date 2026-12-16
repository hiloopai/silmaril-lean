module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Arithmetic
public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Control
public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Permute
public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Stock

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env}

theorem instruction (h : Rep im s) (hf : Fits b s) (op : Op) :
    Agrees b env im s ((Step.instruction b op).plan im [])
      (dispatch b env s op (Step.imm.eval im [])) := by
  cases op with
  | halt | builtin => rfl
  | lit => exact growPlan h hf _
  | dup => exact dupPlan h hf _
  | drop => exact dropPlan h hf _
  | swap => exact swapPlan h hf _
  | over => exact overPlan h hf _
  | rot => exact rotPlan h hf _
  | zeroEq => exact zeroEqPlan h hf _
  | nip => exact nipPlan h hf _
  | tuck => exact tuckPlan h hf _
  | twoDup => exact twoDupPlan h hf _
  | twoDrop => exact twoDropPlan h hf _
  | add => exact arithmetic h hf .add
  | sub => exact arithmetic h hf .sub
  | mul => exact arithmetic h hf .mul
  | and => exact arithmetic h hf .and
  | or => exact arithmetic h hf .or
  | xor => exact arithmetic h hf .xor
  | eq =>
    simpa only [Step.instruction, dispatch, Step.Rel.test, beq_iff_eq] using
      comparison (env := env) h hf .eq
  | lt => exact comparison h hf .slt
  | div => exact divide h hf
  | mod => exact modulo h hf
  | jump => exact jumpPlan h hf
  | jz => exact jzPlan h hf
  | call => exact callPlan h hf
  | ret => exact retPlan h hf _

theorem fetch (h : Rep im s) (hf : Fits b s) :
    Agrees b env im s (Step.stepPlan b im) (openStep b env s) := by
  simp only [Step.stepPlan, h.len, h.pc, indexNat (lengths hf).1, openStep, State.fetch]
  by_cases valid : s.pc.toNat < s.code.length
  · have pair := h.code s.pc.toNat valid
    have pc : index s.pc.toNat = s.pc := by simp [index]
    rw [pc] at pair
    simp only [valid, ↓reduceIte, List.getElem?_eq_getElem valid, ← pair]
    cases Op.decode (im (.slot .op s.pc)) with
    | none => rfl
    | some op =>
      have hi := instruction (env := env) h hf op
      simpa only [Step.imm, Step.pc, Step.Term.eval, h.pc] using hi
  · simp only [valid, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_gt valid)]
    rfl

theorem peekPlan (h : Rep im s) (hf : Fits b s) (i : Cell) :
    (if i.toNat < (im (.hdr .sp)).toNat then (Step.peekCell.eval im [i]).zeroExtend 64
      else -1) = peek s i := by
  rw [h.sp, indexNat (lengths hf).2.1]
  unfold peek
  by_cases hi : i.toNat < s.data.length
  · simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi]
    have pos : im (.hdr .sp) - 1 - i = index (s.data.length - 1 - i.toNat) := by
      have cell : index i.toNat = i := by simp [index]
      have one : index s.data.length - 1 = index (s.data.length - 1) := by
        conv => lhs; lhs; rw [show s.data.length = (s.data.length - 1) + 1 by omega]
        exact backIndex _ 1
      rw [h.sp, one]
      conv => lhs; lhs; rw [show s.data.length - 1 = (s.data.length - 1 - i.toNat) + i.toNat by omega]
      simpa only [cell] using backIndex (s.data.length - 1 - i.toNat) i.toNat
    change (im (.slot .data (im (.hdr .sp) - 1 - i))).zeroExtend 64 = _
    rw [pos, stackRead h.data hi]
  · simp only [hi, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
