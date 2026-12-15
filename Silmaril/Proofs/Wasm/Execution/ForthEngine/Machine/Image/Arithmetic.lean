module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Machine.Image.Data

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {env : Env}
open Step (Cmd Term Rel Bin)

private theorem binaryCases (h : Rep im s) (hf : Fits b s)
    (f : Cell → Cell → Except Status Cell) (cmd : Cmd)
    (full : ∀ (x y : Cell) (xs : List Cell), s.data = y :: x :: xs →
      Agrees b env im s (cmd.plan im [])
        (.done (match f x y with | .ok z => (s.next (z :: xs), .ok) | .error e => (s, e)))) :
    Agrees b env im s ((Step.require 2 cmd).plan im []) (.done (binary s f)) := by
  rw [requirePlan h hf]
  unfold binary
  match he : s.data with
  | [] => simp [Agrees]
  | [_] => simp [Agrees]
  | y :: x :: xs =>
    have hh := full x y xs he
    cases hw : f x y <;> simpa [hw, show ¬ xs.length + 1 + 1 < 2 by omega] using hh

theorem arithmetic (h : Rep im s) (hf : Fits b s) (k : Bin) :
    Agrees b env im s ((Step.binary k).plan im [])
      (.done (binary s fun x y => .ok (k.apply x y))) := by
  apply binaryCases h hf
  intro x y xs hd
  have hr := reducePlan (env := env) h hf hd (.bin k (Step.cell 2) (Step.cell 1))
  simpa only [Term.eval, top1 h hd, top2 h hd] using hr

theorem comparison (h : Rep im s) (hf : Fits b s) (k : Rel) :
    Agrees b env im s ((Step.flag k).plan im [])
      (.done (binary s fun x y => .ok (if k.test x y then -1 else 0))) := by
  apply binaryCases h hf
  intro x y xs hd
  simp only [Cmd.plan, top1 h hd, top2 h hd]
  split
  · exact reducePlan h hf hd (.const (-1))
  · exact reducePlan h hf hd (.const 0)

theorem divide (h : Rep im s) (hf : Fits b s) :
    Agrees b env im s (Step.quotient.plan im []) (.done (binary s quotient)) := by
  apply binaryCases h hf
  intro x y xs hd
  have hr := reducePlan (env := env) h hf hd (.bin .div (Step.cell 2) (Step.cell 1))
  simp only [Term.eval, Bin.apply, top1 h hd, top2 h hd] at hr
  simp only [Cmd.plan, Rel.test, beq_iff_eq, top1 h hd, top2 h hd, Term.eval, quotient]
  split
  · rfl
  · split
    · split
      · simp_all only [and_self, ↓reduceIte, Agrees]
      · simp_all only [and_false, ↓reduceIte]
    · simp_all only [false_and, ↓reduceIte]

theorem modulo (h : Rep im s) (hf : Fits b s) :
    Agrees b env im s ((Step.instruction b .mod).plan im []) (.done (binary s remainder)) := by
  apply binaryCases h hf
  intro x y xs hd
  simp only [Cmd.plan, Rel.test, beq_iff_eq, top1 h hd, Term.eval, remainder]
  split
  · rfl
  · have hr := reducePlan (env := env) h hf hd (.bin .mod (Step.cell 2) (Step.cell 1))
    simpa only [Term.eval, Bin.apply, top1 h hd, top2 h hd] using hr

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
