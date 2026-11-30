module

public import Silmaril.Machine.Lemon.Native.Defs
import Silmaril.Proofs.Machine.Lemon.Native.Frame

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

end Silmaril.Machine.Lemon.Native
