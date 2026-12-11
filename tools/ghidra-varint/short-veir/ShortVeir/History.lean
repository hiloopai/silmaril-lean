module

public import ShortVeir.Path
public import CodecRunner

/-! Connect the finite interpreter derivation to the pinned adapter's
budgeted runner. A bound on all blocks suffices for every marker set. -/

@[expose] public section

namespace ShortVeir
open Veir GhidraReplay.Codec

def tapeOf (hist : History) : List Values :=
  hist.toList.flatMap fun (_,args) => record args []

private theorem pushed (hist : History) (b : BlockPtr) (xs : Values) :
    tapeOf (hist.push (b,xs)) = tapeOf hist ++ record xs [] := by
  simp [tapeOf]

variable {ctx : WfIRContext OpCode}

/-- Once both budgets cover the path, even the full native history
and interpreter state are independent of the two budgets. -/
theorem Walk.bounded (w : Walk ctx b args s n tape m ys) (marker : BlockPtr → Bool)
    (hist : History) :
    ∃ hb : b.InBounds ctx.raw, ∃ history : History, ∃ t : InterpreterState ctx,
      history.size = hist.size + n ∧ tapeOf history = tapeOf hist ++ tape ∧ t.memory = m ∧
      ∀ ticks fuel, n ≤ ticks → n ≤ fuel →
        run marker ticks fuel b args s hb hist = .ok (history, some (t, ys)) := by
  induction w generalizing hist with
  | @ret b args s u ys hb step =>
    refine ⟨hb,hist.push (b,args),u,Array.size_push _,pushed hist _ _,rfl,?_⟩
    intro ticks fuel ht hf
    cases ticks with
    | zero => omega
    | succ k =>
      simp [run, show fuel ≠ 0 by omega, step]
  | @edge b args s u xs q n tape m ys hb step rest ih =>
    obtain ⟨hq,history,t,len,events,eq,done⟩ := ih (hist.push (b,args))
    refine ⟨hb,history,t,?_,?_,eq,?_⟩
    · rw [len, Array.size_push]; omega
    · rw [events, pushed, List.append_assoc]
      unfold record
      split <;> simp
    · intro ticks fuel ht hf
      cases ticks with
      | zero => omega
      | succ k =>
        rw [run]
        simp only [beq_iff_eq, Bool.and_eq_true, show fuel ≠ 0 by omega,
          and_false, ↓reduceIte, step, hq, ↓reduceDIte]
        apply done <;> first | omega | (split <;> omega)

end ShortVeir
