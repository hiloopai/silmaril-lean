module

public import Silmaril.Machine.Abi.SystemV.Execution.Defs

@[expose] public section
namespace Silmaril.Machine.Lemon.Native.Proofs

open Silmaril.X86.Sse9 (XState)
open Silmaril.X86 (Word)

theorem frame {Hook : Type} {watch : Word → Option (Hook × Transfer)} {b : Bounds}
    {exit : Word} {s final : XState} {calls : List (Invocation Hook)}
    (run : Run watch b exit s calls final) :
    s.m.memory.WritesWithin final.m.memory (fun a => b.scratch a ∨ b.writes a) := by
  induction run with
  | ret _ step _ _ => exact step.2.2.2.2
  | next _ step _ _ _ rest => exact step.2.2.2.2.trans rest
  | call _ step _ _ _ _ spEq _ _ _ _ body rest =>
    refine step.2.2.2.2.trans ((body.mono ?_).trans rest)
    intro a inside
    rcases inside with scratch | writes
    · refine Or.inl ⟨scratch.1, Nat.lt_of_lt_of_le scratch.2 ?_⟩
      calc
        _ ≤ _ + 8 := Nat.le_add_right _ 8
        _ = _ := spEq
        _ ≤ _ := step.2.2.1
    · exact Or.inr writes

end Silmaril.Machine.Lemon.Native.Proofs
