module

public import Silmaril.Proofs.Calculi.ForspLisp.Blocks

/-! # Symbolic execution of the fixed transition block -/

public section
namespace Silmaril.Calculi.ForspLisp.Proofs
open Host

variable (p : Profile) (ρ : Bindings) (xs : Stack)

theorem reply (r : Except Fault Value) (k : Kont) :
    effect p Program.reply ρ (.data (.reply r) :: .data (.kont k) :: xs) =
      some (true, .data (.state (.reply r k)) :: xs) := by
  cases r <;> rfl

theorem evaluate (e : Datum) (env : Env) (k : Kont) :
    effect p Program.evaluate ρ (.data (.state (.eval e env k)) :: xs) =
      some (true, .data (.state (step p (.eval e env k))) :: xs) := by
  change effect p Program.interpretForm ρ
    (.data (.form e.view) :: .data (.env env) :: .data (.kont k) :: xs) = _
  simp only [step]
  cases e.view with
  | var x => exact reply p ρ xs (resolve p x env) k
  | _ => rfl

theorem deliver (v : Value) (k : Kont) :
    effect p Program.deliver ρ (.data (.state (.ret v k)) :: xs) =
      some (true, .data (.state (step p (.ret v k))) :: xs) := by
  cases k with
  | branch y z env k =>
    let ρ' := [(.var .k, .data (.kont k)), (.var .env, .data (.env env)),
               (.var .no, .data (.expr z)), (.var .yes, .data (.expr y))] ++ ρ
    change effect p (.test .yes (Program.selectArm .yes) (Program.selectArm .no))
      ρ' (.data (.flag v.truth) :: xs) =
        some (true, .data (.state (.eval (if v.truth then y else z) env k)) :: xs)
    cases v.truth <;> rfl
  | _ => rfl

theorem arguments (f : Value) (es : List Datum) (vs : List Value) (env : Env) (k : Kont) :
    effect p Program.arguments ρ (.data (.state (.args f es vs env k)) :: xs) =
      some (true, .data (.state (step p (.args f es vs env k))) :: xs) := by
  cases es with
  | cons => rfl
  | nil =>
    cases f with
    | datum => rfl
    | builtin x =>
      let ρ' := [(.var .env, .data (.env env)), (.var .vals, .data (.vals vs)),
                 (.var .f, .data (.key (some x))), (.var .tmp, .data (.exprs []))] ++ ρ
      exact reply p ρ' xs (invoke p x vs.reverse) k
    | closure fn saved =>
      cases vs with
      | nil => rfl
      | cons a vs => cases vs <;> rfl

theorem transition (s : State) (live : s.terminal = false) :
    effect p Program.transition ρ (.data (.state s) :: xs) =
      some (true, .data (.state (step p s)) :: xs) := by
  cases s with
  | eval e env k => exact evaluate p ρ xs e env k
  | ret v k => exact deliver p ρ xs v k
  | args f es vs env k => exact arguments p ρ xs f es vs env k
  | _ => cases live

theorem loopZero (s : State) :
    effect p Program.loop ρ [.data (.state s), .data (.fuel 0)] =
      some (false, [.data (.state s)]) := by
  cases s <;> rfl

theorem loopFinal (n : Nat) (s : State) (h : s.terminal = true) :
    effect p Program.loop ρ [.data (.state s), .data (.fuel n)] =
      some (false, [.data (.state s)]) := by
  cases s <;> first | rfl | cases h

theorem loopNext (n : Nat) (s : State) (live : s.terminal = false) :
    effect p Program.loop ρ [.data (.state s), .data (.fuel (n + 1))] =
      some (true, [.data (.state (step p s)), .data (.fuel n)]) := by
  have h := transition p ((.var .s, .data (.state s)) :: ρ) [.data (.fuel n)] s live
  cases s <;> first | exact h | cases live

end Silmaril.Calculi.ForspLisp.Proofs
