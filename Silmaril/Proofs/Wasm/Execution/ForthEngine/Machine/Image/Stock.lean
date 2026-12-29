module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Data

/-! Single-step plans for the stock test and pair operations. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env} {x y : Cell} {xs : List Cell}

private theorem replacePlan (h : Rep im s) (hf : Fits b s) (hd : s.data = x :: xs) (v : Cell) :
    Agrees b env im s ((Step.replaceTop v).plan im []) (.done (s.next (v :: xs), .ok)) := by
  change Agrees b env im s (.commit none
    [(.slot .data (im (.hdr .sp) - 1), v), (.hdr .pc, im (.hdr .pc) + 1)]) _
  rw [pos1 h hd, h.pc]
  have tail := (hd ▸ h.data).2
  have hn := (lengths hf).2.1
  simp only [hd, List.length_cons] at hn
  simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr, codeSlot,
    stackOther, h.sp, h.len, h.rp, h.code, h.ret, StackAt, stackAbove xs .data v (Nat.le_refl _) (by omega), tail, State.next,
    State.size, hd, demand]

theorem zeroEqPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .zeroEq).plan im []) (dispatch b env s .zeroEq imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] => simp [Agrees]
  | x :: tail =>
    simp only [Step.Cmd.plan, Step.Rel.test, top1 h hd]
    simp [Step.Term.eval]
    split <;> exact replacePlan h hf hd _

theorem nipPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .nip).plan im []) (dispatch b env s .nip imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] | [_] => simp [Agrees]
  | _ :: _ :: tail =>
    have hp := reducePlan (env := env) h hf hd (Step.cell 1)
    rw [top1 h hd] at hp
    simpa [show ¬ tail.length + 1 + 1 < 2 by omega] using hp

theorem twoDropPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .twoDrop).plan im []) (dispatch b env s .twoDrop imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] | [_] => simp [Agrees]
  | _ :: _ :: tail =>
    simp [show ¬ tail.length + 1 + 1 < 2 by omega]
    change Agrees b env im s (.commit none
      [(.hdr .sp, im (.hdr .sp) - 2), (.hdr .pc, im (.hdr .pc) + 1)]) _
    rw [pos2 h hd, h.pc]
    have ht := (hd ▸ h.data).2.2
    simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr, h.len, h.rp,
      h.code, h.ret, ht, State.next, State.size, hd, demand]
    omega

/-- The final slot alone determines approval. Neither refusal installs any writes. -/
private theorem reserve (ys : List Cell) (i : Cell) (ws : List (Loc × Cell))
    (slot : ys.length ≤ b.data.toNat → i.toNat + 1 = ys.length)
    (rep : ys.length ≤ b.data.toNat → Rep (Step.applyWrites im ws) (s.next ys)) :
    Agrees b env im s
      (if ys.length ≤ b.data.toNat then .commit (some i) ws else .done .dataLimit)
      (.done (growTo b env s ys)) := by
  by_cases space : ys.length ≤ b.data.toNat
  · simp only [growTo, space, Nat.not_lt_of_ge space, ↓reduceIte]
    by_cases grant : env.need ys.length = true
    · simp [Agrees, granted, demand, slot space, grant, rep space]
      simp only [State.size, State.next]
      omega
    · simp [Agrees, granted, slot space, grant]
  · simp [growTo, space, Nat.lt_of_not_ge space, Agrees]

theorem tuckPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .tuck).plan im []) (dispatch b env s .tuck imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] | [_] => simp [Agrees]
  | x :: y :: tail =>
    simp [show ¬ tail.length + 1 + 1 < 2 by omega]
    let i := im (.hdr .sp)
    change Agrees b env im s
      (if decide (i.toNat < b.data.toNat) then .commit (some i)
        [(.slot .data i, (Step.cell 1).eval im []), (.hdr .sp, i + 1),
         (.slot .data (i - 1), (Step.cell 2).eval im []),
         (.slot .data (i - 2), (Step.cell 1).eval im []), (.hdr .pc, im (.hdr .pc) + 1)]
       else .done .dataLimit) _
    have hn := (lengths hf).2.1
    have count : i.toNat + 1 = (x :: y :: x :: tail).length := by
      rw [show i = _ from h.sp, indexNat hn, hd]
      rfl
    simp only [decide_eq_true_eq, ← Nat.succ_le_iff, Nat.succ_eq_add_one, count, top1 h hd, top2 h hd, h.pc]
    apply reserve _ _ _ (fun _ => count)
    intro _
    unfold i
    rw [pos1 h hd, pos2 h hd, h.sp, indexSucc, hd]
    simp only [List.length_cons]
    have ht := (hd ▸ h.data).2.2
    simp only [hd, List.length_cons] at hn
    have h01 : index tail.length ≠ index (tail.length + 1) := indexLT (by omega) (by omega)
    have h02 : index tail.length ≠ index (tail.length + 1 + 1) := indexLT (by omega) hn
    have h12 : index (tail.length + 1) ≠ index (tail.length + 1 + 1) := indexLT (by omega) hn
    simp [Step.applyWrites, repIff, codeHdr, stackHdr, codeSlot, stackOther, h.len,
      h.rp, h.code, h.ret, StackAt, h01.symm, h02.symm, h12.symm, State.next]
    simp (disch := omega) [stackAbove, stackHdr, ht]

theorem twoDupPlan (h : Rep im s) (hf : Fits b s) (imm : Cell) :
    Agrees b env im s ((Step.instruction b .twoDup).plan im []) (dispatch b env s .twoDup imm) := by
  simp only [Step.instruction, requirePlan h hf, dispatch]
  match hd : s.data with
  | [] | [_] => simp [Agrees]
  | x :: y :: tail =>
    simp [show ¬ tail.length + 1 + 1 < 2 by omega]
    let i := im (.hdr .sp)
    change Agrees b env im s
      (if decide (i.toNat < (index (b.data.toNat - 1)).toNat) then .commit (some (i+1))
        [(.slot .data i, (Step.cell 2).eval im []), (.slot .data (i+1), (Step.cell 1).eval im []),
         (.hdr .sp, i+1+1), (.hdr .pc, im (.hdr .pc) + 1)]
       else .done .dataLimit) _
    have hn := (lengths hf).2.1
    have limit := b.data.isLt
    have test : i.toNat < (index (b.data.toNat - 1)).toNat ↔
        (x :: y :: s.data).length ≤ b.data.toNat := by
      rw [show i = _ from h.sp, indexNat hn, indexNat (by omega)]
      simp only [List.length_cons]
      omega
    rw [← hd]
    simp only [decide_eq_true_eq, test, top1 h hd, top2 h hd, h.pc]
    simp only [i, h.sp, indexSucc]
    apply reserve
    · intro space
      simp only [List.length_cons] at space ⊢
      rw [indexNat (by omega)]
    · intro space
      simp only [List.length_cons] at space
      have distinct : index s.data.length ≠ index (s.data.length + 1) := indexLT (by omega) (by omega)
      simp [Step.applyWrites, repIff, codeHdr, stackHdr, codeSlot, stackOther,
        h.len, h.rp, h.code, h.ret, StackAt, distinct, State.next]
      simp (disch := omega) [stackAbove, h.data]

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
