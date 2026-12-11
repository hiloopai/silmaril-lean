module

public import Silmaril.Calculi.ForspLisp.Demo
public import Silmaril.Proofs.Calculi.ForspLisp.Correctness

/-! # Reader equality and execution of the printed source -/

public section
namespace Silmaril.Calculi.ForspLisp.Proofs

-- The kernel reduces the shared lexer and reader on the fixed string.
set_option maxRecDepth 16384 in
theorem source : Host.readSource = .ok [Host.interpreter] := rfl

theorem text (p : Profile) (n : Nat) (src : String) :
    evalText p n src = (read src).map (fun e => run p n (.start e)) := by
  unfold evalText
  rw [source]
  cases read src with
  | error => rfl
  | ok e =>
    have h := sufficient (fromStart p n e) (Nat.le_refl _)
    unfold Host.start at h
    simp only [Bind.bind, Except.bind, h, Host.observe, Host.output, Except.map]
    rfl

set_option maxRecDepth 4096 in
theorem factorial : evalText Profiles.extended 206 Demo.factorial =
    .ok (.done (.datum (.num 120))) := by
  rw [text]
  rfl

private def spinInput : Datum :=
  .list [.list [.sym "rec", .sym "loop", .list [.sym "x"], .list [.sym "loop", .sym "x"]], .num 0]

theorem spin (p : Profile) (n : Nat) :
    ∃ s, evalText p n Demo.spin = .ok s ∧ s.terminal = false := by
  let init := State.start spinInput
  let repeatState := run p 7 init
  have live : repeatState.terminal = false := rfl
  have back : run p 7 repeatState = repeatState := rfl
  have cycle (i : Nat) : run p (7 * (i + 1)) init = repeatState := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ, runAdd, ih, back]
  refine ⟨run p n init, ?_, ?_⟩
  · rw [text, show read Demo.spin = .ok spinInput by rfl]
    rfl
  · cases h : (run p n init).terminal with
    | false => rfl
    | true =>
      have later := cycle n
      rw [show 7 * (n + 1) = n + (6 * n + 7) by omega, runAdd, terminal h] at later
      rw [later, live] at h
      cases h

end Silmaril.Calculi.ForspLisp.Proofs
