module

public import Silmaril.Machine.BNIL.VeIRCore

public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL.VeIRCore

private theorem execFrom_budget {blocks : Blocks} {returns fuel : Nat}
    {frame : Frame} {words : List UInt64}
    (ok : execFrom blocks returns fuel frame = .ok words) (budget : Nat) :
    execFrom blocks returns budget frame = .ok words ∨
      execFrom blocks returns budget frame = .error "VeIR instruction budget exhausted" := by
  induction fuel generalizing budget frame with
  | zero => contradiction
  | succ fuel ih =>
    cases budget with
    | zero => exact .inr rfl
    | succ budget =>
      rw [execFrom] at ok ⊢
      cases one : step blocks returns frame with
      | error => simp [one, bind, Except.bind] at ok
      | ok result =>
        rw [one] at ok
        cases result with
        | done => exact .inl ok
        | next frame' => exact ih (frame := frame') ok budget

/-- Once execution succeeds, every instruction budget either returns that
    same wire or reports fuel exhaustion. In particular no smaller budget can
    expose an LLVM error on the way to a semantic trap or normal return. -/
theorem exec_budget {m : VeIRModule} {fuel : Nat} {words : List UInt64}
    (ok : exec m fuel = .ok words) (budget : Nat) :
    exec m budget = .ok words ∨ exec m budget = .error "VeIR instruction budget exhausted" := by
  revert ok
  unfold exec
  cases buildBlockMap m.blocks with
  | error => intro h; contradiction
  | ok blocks =>
    cases m.blocks[0]? with
    | none => intro h; contradiction
    | some first =>
      cases enter : transfer blocks {} ⟨first.label, []⟩ with
      | error => simp [enter, bind, Except.bind]
      | ok frame =>
        simp only [enter, bind, Except.bind]
        exact fun ok => execFrom_budget ok budget

end Silmaril.Proofs.Machine.BNIL.Simulation
