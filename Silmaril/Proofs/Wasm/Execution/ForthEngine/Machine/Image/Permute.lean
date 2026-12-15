module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Data

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env} {x y z : Cell} {xs : List Cell}

private theorem swap (h : Rep im s) (hf : Fits b s) (hd : s.data = x :: y :: xs) :
    Agrees b env im s
      (.commit none [(.slot .data (im (.hdr .sp) - 1), y),
                     (.slot .data (im (.hdr .sp) - 2), x), (.hdr .pc, im (.hdr .pc) + 1)])
      (.done (s.next (y :: x :: xs), .ok)) := by
  rw [pos1 h hd, pos2 h hd, h.pc]
  have tail := (hd ▸ h.data).2.2
  have hn := (lengths hf).2.1
  simp only [hd, List.length_cons] at hn
  have h01 : index xs.length ≠ index (xs.length + 1) := indexLT (by omega) (by omega)
  simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr,
    codeSlot, stackOther, h.sp, h.len, h.rp, h.code, h.ret, StackAt, h01.symm,
    State.next, State.size, hd, demand]
  simp (disch := omega) [stackAbove, tail]

private theorem rot (h : Rep im s) (hf : Fits b s) (hd : s.data = x :: y :: z :: xs) :
    Agrees b env im s
      (.commit none [(.slot .data (im (.hdr .sp) - 1), z),
                     (.slot .data (im (.hdr .sp) - 2), x),
                     (.slot .data (im (.hdr .sp) - 3), y), (.hdr .pc, im (.hdr .pc) + 1)])
      (.done (s.next (z :: x :: y :: xs), .ok)) := by
  rw [pos1 h hd, pos2 h hd, pos3 h hd, h.pc]
  have tail := (hd ▸ h.data).2.2.2
  have hn := (lengths hf).2.1
  simp only [hd, List.length_cons] at hn
  have h01 : index xs.length ≠ index (xs.length + 1) := indexLT (by omega) (by omega)
  have h02 : index xs.length ≠ index (xs.length + 1 + 1) := indexLT (by omega) (by omega)
  have h12 : index (xs.length + 1) ≠ index (xs.length + 1 + 1) := indexLT (by omega) (by omega)
  simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr,
    codeSlot, stackOther, h.sp, h.len, h.rp, h.code, h.ret, StackAt,
    h01.symm, h02.symm, h12.symm, State.next, State.size, hd, demand]
  simp (disch := omega) [stackAbove, tail]

theorem swapPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .swap).plan im []) (dispatch b env s .swap imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] | [_] => simp [Agrees]
  | x :: y :: tail =>
    simp [show ¬ tail.length + 1 + 1 < 2 by omega]
    change Agrees b env im s
      (.commit none [(.slot .data (im (.hdr .sp) - 1), (Step.cell 2).eval im []),
                     (.slot .data (im (.hdr .sp) - 2), (Step.cell 1).eval im []),
                     (.hdr .pc, im (.hdr .pc) + 1)]) _
    rw [top1 h hd, top2 h hd]
    exact swap h hf hd

theorem rotPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .rot).plan im []) (dispatch b env s .rot imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] | [_] | [_, _] => simp [Agrees]
  | x :: y :: z :: tail =>
    simp [show ¬ tail.length + 1 + 1 + 1 < 3 by omega]
    change Agrees b env im s
      (.commit none [(.slot .data (im (.hdr .sp) - 1), (Step.cell 3).eval im []),
                     (.slot .data (im (.hdr .sp) - 2), (Step.cell 1).eval im []),
                     (.slot .data (im (.hdr .sp) - 3), (Step.cell 2).eval im []),
                     (.hdr .pc, im (.hdr .pc) + 1)]) _
    rw [top1 h hd, top2 h hd, top3 h hd]
    exact rot h hf hd

theorem dupPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .dup).plan im []) (dispatch b env s .dup imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] => simp [Agrees]
  | _ :: _ =>
    have hp := growPlan (env := env) h hf (Step.cell 1)
    rw [top1 h hd] at hp
    simpa using hp

theorem overPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .over).plan im []) (dispatch b env s .over imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] | [_] => simp [Agrees]
  | _ :: _ :: tail =>
    have hp := growPlan (env := env) h hf (Step.cell 2)
    rw [top2 h hd] at hp
    simpa [show ¬ tail.length + 1 + 1 < 2 by omega] using hp

theorem dropPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .drop).plan im []) (dispatch b env s .drop imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] => simp [Agrees]
  | _ :: _ =>
    simp
    change Agrees b env im s (.commit none
      [(.hdr .sp, im (.hdr .sp) - 1), (.hdr .pc, im (.hdr .pc) + 1)]) _
    rw [h.pc]
    exact popPlan h hd _

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
