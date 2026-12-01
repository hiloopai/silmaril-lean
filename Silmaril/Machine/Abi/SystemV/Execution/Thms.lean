module

public import Silmaril.Machine.Abi.SystemV.Execution.Defs
import Silmaril.Proofs.Machine.Abi.SystemV.Execution.Frame
import Silmaril.Proofs.Machine.Abi.SystemV.Execution.Continue
import Silmaril.Proofs.Machine.Abi.SystemV.Execution.Retirement

public section
namespace Silmaril.Machine.Lemon.Native

open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)

theorem Run.frame {Hook : Type} {watch : Word → Option (Hook × Transfer)} {b : Bounds}
    {exit : Word} {s final : XState} {calls : List (Invocation Hook)}
    (run : Run watch b exit s calls final) :
    s.m.memory.WritesWithin final.m.memory (fun a => b.scratch a ∨ b.writes a) :=
  Proofs.frame run

theorem Run.firstStep {Hook : Type} {watch : Word → Option (Hook × Transfer)} {b : Bounds}
    {exit : Word} {s final : XState} {calls : List (Invocation Hook)}
    (run : Run watch b exit s calls final) : ∃ next, b.Step s next := by
  cases run <;> exact ⟨_, by assumption⟩

theorem not_total_of_stuck {Hook : Type} {b : Bounds} {watch : Word → Option (Hook × Transfer)}
    {exit : Word} {s : XState} {post : List (Invocation Hook) → XState → Prop}
    (stuck : Silmaril.X86.Str9FsXN.step s = none) : ¬ Total b watch exit s post := by
  rintro ⟨⟨_, _, run⟩, _⟩
  obtain ⟨_, h⟩ := run.firstStep
  simpa [stuck] using h.2.2.2.1

/-- Inline a provider return at its real continuation while retaining the
provider's ordered observations. This permits nested internalized calls. -/
theorem Run.continueAfter {Hook : Type} {watch : Word → Option (Hook × Transfer)}
    {b : Bounds} {resume exit : Word} {entry after final : XState}
    {bodyCalls restCalls : List (Invocation Hook)} {high : Nat}
    (body : Run watch {b with stackHigh := high} resume entry bodyCalls after)
    (fits : high + 8 ≤ b.stackHigh) (returnsTo : watch resume = none)
    (rest : Run watch b exit after restCalls final) :
    Run watch b exit entry (bodyCalls ++ restCalls) final :=
  Proofs.continueAfter body fits returnsTo rest

/-- Every recorded return consists of actual retired steps up to the first
exit at the enclosing activation's stack depth. -/
theorem Run.retires {Hook : Type} {watch : Word → Option (Hook × Transfer)}
    {b exit s calls final} (run : Run watch b exit s calls final) :
    Relation.ReflTransGen (fun u v => sp u ≤ b.stackHigh ∧ ¬ b.atExit exit u ∧
      Silmaril.X86.Str9FsXN.step u = some v) s final ∧ b.atExit exit final :=
  Proofs.retires run

theorem Run.final_unique {Hook Hook' : Type}
    {watch : Word → Option (Hook × Transfer)} {watch' : Word → Option (Hook' × Transfer)}
    {b exit s calls final calls' final'}
    (left : Run watch b exit s calls final) (right : Run watch' b exit s calls' final') :
    final = final' :=
  Proofs.finalUnique left right

end Silmaril.Machine.Lemon.Native
