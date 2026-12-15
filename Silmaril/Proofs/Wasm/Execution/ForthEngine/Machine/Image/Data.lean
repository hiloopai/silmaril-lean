module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Loading

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env} {x y z : Cell} {xs : List Cell}

theorem requirePlan (h : Rep im s) (hf : Fits b s) (n : Cell) (body : Step.Cmd) :
    (Step.require n body).plan im [] =
      if s.data.length < n.toNat then .done .underflow else body.plan im [] := by
  simp only [Step.require, Step.Cmd.plan, Step.Rel.test, Step.Term.eval, Step.sp,
    h.sp, indexNat (lengths hf).2.1, decide_eq_true_eq]

theorem pos1 (h : Rep im s) (hd : s.data = x :: xs) :
    im (.hdr .sp) - 1 = index xs.length := by
  rw [h.sp, hd, List.length_cons]
  exact backIndex _ 1

theorem pos2 (h : Rep im s) (hd : s.data = x :: y :: xs) :
    im (.hdr .sp) - 2 = index xs.length := by
  rw [h.sp, hd, List.length_cons, List.length_cons]
  exact backIndex _ 2

theorem pos3 (h : Rep im s) (hd : s.data = x :: y :: z :: xs) :
    im (.hdr .sp) - 3 = index xs.length := by
  rw [h.sp, hd, List.length_cons, List.length_cons, List.length_cons]
  exact backIndex _ 3

theorem top1 (h : Rep im s) (hd : s.data = x :: xs) :
    (Step.cell 1).eval im [] = x := by
  change im (.slot .data (im (.hdr .sp) - 1)) = _
  rw [pos1 h hd]
  exact (hd ▸ h.data).1

theorem top2 (h : Rep im s) (hd : s.data = x :: y :: xs) :
    (Step.cell 2).eval im [] = y := by
  change im (.slot .data (im (.hdr .sp) - 2)) = _
  rw [pos2 h hd]
  exact (hd ▸ h.data).2.1

theorem top3 (h : Rep im s) (hd : s.data = x :: y :: z :: xs) :
    (Step.cell 3).eval im [] = z := by
  change im (.slot .data (im (.hdr .sp) - 3)) = _
  rw [pos3 h hd]
  exact (hd ▸ h.data).2.2.1

theorem growPlan (h : Rep im s) (hf : Fits b s) (v : Step.Term) :
    Agrees b env im s ((Step.pushCell b v [Step.advance]).plan im [])
      (.done (growData b env s (v.eval im []))) := by
  let i := im (.hdr .sp)
  change Agrees b env im s
    (if decide (i.toNat < b.data.toNat) then
      .commit (some i)
        [(.slot .data i, v.eval im []), (.hdr .sp, i + 1), (.hdr .pc, im (.hdr .pc) + 1)]
    else .done .dataLimit) _
  have hn := (lengths hf).2.1
  simp only [i, h.sp, indexNat hn, decide_eq_true_eq, growData, push, h.pc]
  by_cases ok : s.data.length < b.data.toNat
  · simp only [ok, Nat.not_le_of_gt ok, ↓reduceIte]
    by_cases grant : env.need (s.data.length + 1) = true
    · simp [Agrees, granted, indexNat hn, grant, Step.applyWrites, State.next, State.size, demand]
      exact ⟨pcPut (pushRep h hf _) _, by omega⟩
    · simp [Agrees, granted, indexNat hn, grant]
  · simp [ok, Nat.le_of_not_gt ok, Agrees]

theorem popPlan (h : Rep im s) (hd : s.data = x :: xs) (p : Cell) :
    Agrees b env im s (.commit none [(.hdr .sp, im (.hdr .sp) - 1), (.hdr .pc, p)])
      (.done ({ s with pc := p, data := xs }, .ok)) := by
  rw [pos1 h hd]
  have tail := (hd ▸ h.data).2
  simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr, h.len, h.rp,
    h.code, h.ret, tail, State.size, hd, demand]
  omega

theorem reducePlan (h : Rep im s) (hf : Fits b s) (hd : s.data = x :: y :: xs) (v : Step.Term) :
    Agrees b env im s ((Step.reduce v).plan im [])
      (.done (s.next (v.eval im [] :: xs), .ok)) := by
  change Agrees b env im s (.commit none [(.slot .data (im (.hdr .sp) - 2), v.eval im []),
    (.hdr .sp, im (.hdr .sp) - 1), (.hdr .pc, im (.hdr .pc) + 1)]) _
  rw [pos2 h hd, pos1 h hd, h.pc]
  have tail := (hd ▸ h.data).2.2
  have hn : xs.length < 2^32 := by
    have := (lengths hf).2.1
    simp only [hd, List.length_cons] at this; omega
  simp [Agrees, granted, Step.applyWrites, repIff, codeHdr, stackHdr, codeSlot, stackOther,
    h.len, h.rp, h.code, h.ret, StackAt, stackAbove xs .data _ (Nat.le_refl _) hn, tail,
    State.next, State.size, hd, demand]
  omega

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
