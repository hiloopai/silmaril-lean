module

public import Silmaril.Machine.Abi.SystemV.Execution.Defs

@[expose] public section
namespace Silmaril.Machine.Lemon.Native.Proofs

open Silmaril.X86.Sse9 (XState)
open Silmaril.X86 (Word)

private theorem spBound {Hook : Type} {watch : Word → Option (Hook × Transfer)}
    {b exit s calls final} (run : Run watch b exit s calls final) : sp s ≤ b.stackHigh := by
  cases run with
  | ret _ step _ _ | next _ step _ _ _ | call _ step _ _ _ _ _ _ _ _ =>
    exact step.2.2.1

private theorem widen {b : Bounds} {high : Nat} {s t : XState}
    (step : ({ b with stackHigh := high } : Bounds).Step s t)
    (fits : high ≤ b.stackHigh) : b.Step s t := by
  refine ⟨step.1, step.2.1, step.2.2.1.trans fits, step.2.2.2.1, step.2.2.2.2.mono ?_⟩
  rintro a (scratch | writes)
  · exact Or.inl ⟨scratch.1, scratch.2.trans_le fits⟩
  · exact Or.inr writes

private theorem inside {b : Bounds} {exit : Word} {s : XState} (bound : sp s ≤ b.stackHigh) :
    ¬ b.atExit exit s := fun reached => by have := reached.2; omega

/-- Inline the body execution under the caller's stack budget. -/
theorem continueAfter {Hook : Type} {watch : Word → Option (Hook × Transfer)}
    {b : Bounds} {resume exit : Word} {entry after final : XState}
    {bodyCalls restCalls : List (Invocation Hook)} {high : Nat}
    (body : Run watch {b with stackHigh := high} resume entry bodyCalls after)
    (fits : high + 8 ≤ b.stackHigh) (returnsTo : watch resume = none)
    (rest : Run watch b exit after restCalls final) :
    Run watch b exit entry (bodyCalls ++ restCalls) final := by
  have le : high ≤ b.stackHigh := by omega
  generalize budgetEq : ({ b with stackHigh := high } : Bounds) = budget at body
  induction body with
  | ret _ step _ reached =>
    subst_vars
    exact .next (inside (step.2.2.1.trans le)) (widen step le)
      (inside (reached.2.trans_le fits)) (reached.1.symm ▸ returnsTo) rest
  | next _ step _ ordinary tail ih =>
    subst_vars
    exact .next (inside (step.2.2.1.trans le)) (widen step le)
      (inside ((spBound tail).trans le)) ordinary (ih returnsTo rest rfl)
  | call _ step _ watched transfer caller callStack abi child returnABI _ _ ih =>
    subst_vars
    have before := (show sp _ ≤ high from step.2.2.1)
    exact .call (inside (before.trans le)) (widen step le)
      (inside (by omega)) watched transfer caller callStack abi
      child returnABI (ih returnsTo rest rfl)

end Silmaril.Machine.Lemon.Native.Proofs
