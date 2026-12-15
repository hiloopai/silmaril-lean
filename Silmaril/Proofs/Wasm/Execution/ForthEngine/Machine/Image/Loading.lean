module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Lanes

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env}
open Step (Cmd Term Bin Rel Dest)

theorem pcPut (h : Rep im s) (v : Cell) : Rep (im.put (.hdr .pc) v) { s with pc := v } := by
  simp [repIff, codeHdr, stackHdr, h.sp, h.rp, h.len, h.code, h.data, h.ret]

theorem resetPlan :
    Agrees b env im s (Step.resetCmd.plan im []) (.done (reset, .ok)) := by
  simp [Step.resetCmd, Cmd.plan, Step.snapshot, Term.eval, Dest.eval, Agrees, granted,
    Step.applyWrites, repIff, reset, CodeAt, StackAt, index, State.size, demand]

theorem enterPlan (h : Rep im s) (hf : Fits b s) (p : Cell) :
    Agrees b env im s (Step.enterCmd.plan im [p]) (.done (enter s p)) := by
  have hn := indexNat (lengths hf).1
  change Agrees b env im s
    (if decide (p.toNat < (im (.hdr .len)).toNat) then
      .commit none [(.hdr .pc, p), (.hdr .rp, 0)] else .done .badPC) (.done (enter s p))
  simp only [h.len, hn, decide_eq_true_eq, enter]
  split
  · simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr, h.sp, h.len, h.code,
      h.data, StackAt, State.size, demand]
    omega
  · rfl

theorem appendPlan (h : Rep im s) (hf : Fits b s) (w : InstrPair) :
    Agrees b env im s ((Step.appendCmd b).plan im [w.1, w.2]) (.done (append b env s w)) := by
  let i := im (.hdr .len)
  change Agrees b env im s
    (if decide (i.toNat < b.code.toNat) then
      .commit (some i) [(.slot .op i, w.1), (.slot .imm i, w.2), (.hdr .len, i + 1)]
    else .done .codeLimit) (.done (append b env s w))
  have hn := (lengths hf).1
  simp only [i, h.len, indexNat hn, decide_eq_true_eq, append]
  by_cases ok : s.code.length < b.code.toNat
  · simp only [ok, Nat.not_le_of_gt ok, ↓reduceIte]
    split <;> rename_i grant
    · simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr, stackOther,
        h.pc, h.sp, h.rp, h.ret, h.data, codeAppend h.code hn,
        State.size, demand, indexNat hn, grant]
      exact ⟨indexSucc _, by omega⟩
    · simp [Agrees, granted, indexNat hn, grant]
  · simp [ok, Nat.le_of_not_gt ok, Agrees]

theorem pushRep (h : Rep im s) (hf : Fits b s) (v : Cell) :
    Rep ((im.put (.slot .data (index s.data.length)) v).put (.hdr .sp) (index s.data.length + 1))
      { s with data := v :: s.data } := by
  have hn := (lengths hf).2.1
  simp [repIff, codeHdr, codeSlot, stackHdr, stackOther, StackAt,
    stackAbove s.data .data v (Nat.le_refl _) hn, h.pc, h.len, h.rp, h.ret, h.data, h.code]
  exact indexSucc _

theorem pushPlan (h : Rep im s) (hf : Fits b s) (x : Cell) :
    Agrees b env im s ((Step.pushCmd b).plan im [x]) (.done (push b env s x)) := by
  let i := im (.hdr .sp)
  change Agrees b env im s
    (if decide (i.toNat < b.data.toNat) then
      .commit (some i) [(.slot .data i, x), (.hdr .sp, i + 1)]
    else .done .dataLimit) (.done (push b env s x))
  have hn := (lengths hf).2.1
  simp only [i, h.sp, indexNat hn, decide_eq_true_eq, push]
  by_cases ok : s.data.length < b.data.toNat
  · simp only [ok, Nat.not_le_of_gt ok, ↓reduceIte]
    split <;> rename_i grant
    · simp [Agrees, granted, indexNat hn, grant, Step.applyWrites,
        State.size, demand]
      exact ⟨pushRep h hf x, by omega⟩
    · simp [Agrees, granted, indexNat hn, grant]
  · simp [ok, Nat.le_of_not_gt ok, Agrees]

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
