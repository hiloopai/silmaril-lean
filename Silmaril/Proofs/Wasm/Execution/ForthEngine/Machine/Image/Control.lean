module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Data

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env}
open Step (Cmd Term Rel)

private theorem target (h : Rep im s) (hf : Fits b s) (t : Term) (body : Cmd) :
    (Step.target t body).plan im [] =
      if (t.eval im []).toNat < s.code.length then body.plan im [] else .done .badPC := by
  simp only [Step.target, Cmd.plan, Rel.test, Term.eval, Step.len, h.len,
    indexNat (lengths hf).1, decide_eq_true_eq]

theorem jumpPlan (h : Rep im s) (hf : Fits b s) :
    Agrees b env im s ((Step.instruction b .jump).plan im [])
      (dispatch b env s .jump (Step.imm.eval im [])) := by
  simp only [Step.instruction, target h hf, dispatch]
  split
  · simp [Agrees, granted, Step.applyWrites, Cmd.plan, Step.snapshot, Step.Dest.eval,
      pcPut h, demand, State.size]
  · rfl

theorem jzPlan (h : Rep im s) (hf : Fits b s) :
    Agrees b env im s ((Step.instruction b .jz).plan im [])
      (dispatch b env s .jz (Step.imm.eval im [])) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] => simp [Agrees]
  | x :: xs =>
    simp only [Cmd.plan, Rel.test, Term.eval, top1 h hd, target h hf, beq_iff_eq]
    by_cases hz : x = 0
    · simp [hz]
      split
      · exact popPlan h hd _
      · rfl
    · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
      simp
      change Agrees b env im s (.commit none
        [(.hdr .sp, im (.hdr .sp) - 1), (.hdr .pc, im (.hdr .pc) + 1)]) _
      rw [h.pc]
      exact popPlan h hd _

theorem callPlan (h : Rep im s) (hf : Fits b s) :
    Agrees b env im s ((Step.instruction b .call).plan im [])
      (dispatch b env s .call (Step.imm.eval im [])) := by
  simp only [Step.instruction, target h hf, dispatch]
  by_cases addr : (Step.imm.eval im []).toNat < s.code.length
  · simp only [addr, Nat.not_le_of_gt addr, ↓reduceIte]
    let i := im (.hdr .rp)
    change Agrees b env im s
      (if decide (i.toNat < b.returns.toNat) then
        .commit (some i) [(.slot .ret i, im (.hdr .pc) + 1),
                          (.hdr .rp, i + 1), (.hdr .pc, Step.imm.eval im [])]
      else .done .returnLimit) _
    have hn := (lengths hf).2.2
    simp only [i, h.rp, h.pc, indexNat hn, decide_eq_true_eq]
    by_cases room : s.ret.length < b.returns.toNat
    · simp only [room, Nat.not_le_of_gt room, ↓reduceIte]
      split <;> rename_i grant
      · simp [Agrees, granted, indexNat hn, grant, Step.applyWrites, repIff,
          codeHdr, codeSlot, stackHdr, stackOther, StackAt, h.sp, h.len, h.code, h.data,
          stackAbove s.ret .ret _ (Nat.le_refl _) hn, h.ret, State.size, demand]
        exact indexSucc _
      · simp [Agrees, granted, indexNat hn, grant]
    · simp [room, Nat.le_of_not_gt room, Agrees]
  · simp [addr, Nat.le_of_not_gt addr, Agrees]

theorem retPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .ret).plan im []) (dispatch b env s .ret imm) := by
  simp only [Step.instruction, Cmd.plan, Rel.test, Term.eval, Step.rp, beq_iff_eq,
    target h hf, dispatch]
  match hd : s.ret with
  | [] => simp [h.rp, hd, index, Agrees]
  | p :: rs =>
    have hn : im (.hdr .rp) ≠ 0 := by
      have hn := indexNat (lengths hf).2.2
      rw [← h.rp, hd] at hn
      intro he; simp [he] at hn
    have pos : im (.hdr .rp) - 1 = index rs.length := by
      rw [h.rp, hd, List.length_cons]
      exact backIndex _ 1
    have head := (hd ▸ h.ret).1
    have tail := (hd ▸ h.ret).2
    simp only [hn, ↓reduceIte, Step.back, Term.eval, Step.Bin.apply, pos, head]
    split
    · change Agrees b env im s (.commit none [(.hdr .rp, im (.hdr .rp) - 1),
        (.hdr .pc, im (.slot .ret (im (.hdr .rp) - 1)))]) _
      rw [pos, head]
      simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr, h.len, h.sp,
        h.code, h.data, tail, State.size, hd, demand]
      omega
    · rfl

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
