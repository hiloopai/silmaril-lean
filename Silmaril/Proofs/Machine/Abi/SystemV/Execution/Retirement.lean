module

public import Silmaril.Machine.Abi.SystemV.Execution.Defs
public import Mathlib.Logic.Relation

@[expose] public section
namespace Silmaril.Machine.Lemon.Native.Proofs

open Silmaril.X86.Sse9 (XState)
open Silmaril.X86 (Word)
open Silmaril.X86.Str9FsXN (step)

theorem retires {Hook : Type} {watch : Word → Option (Hook × Transfer)}
    {b exit s calls final} (run : Run watch b exit s calls final) :
    Relation.ReflTransGen
      (fun u v => sp u ≤ b.stackHigh ∧ ¬ b.atExit exit u ∧ step u = some v) s final ∧
    b.atExit exit final := by
  induction run with
  | ret inside actual _ stop => exact ⟨.single ⟨actual.2.2.1, inside, actual.2.2.2.1⟩, stop⟩
  | next inside actual _ _ _ rest =>
    exact ⟨rest.1.head ⟨actual.2.2.1, inside, actual.2.2.2.1⟩, rest.2⟩
  | @call b exit resume s entry after final calls hook kind
      inside actual _ _ _ _ pushed _ _ _ _ body rest =>
    have childBound : sp entry + 8 ≤ b.stackHigh := by rw [pushed]; exact actual.2.2.1
    have lift : Relation.ReflTransGen
        (fun u v => sp u ≤ b.stackHigh ∧ ¬ b.atExit exit u ∧ step u = some v) entry after := by
      refine Relation.ReflTransGen.mono (fun u v h => ?_) _ _ body.1
      have depth : sp u ≤ sp entry := h.1
      refine ⟨by omega, fun reached => ?_, h.2.2⟩
      have stop := reached.2
      omega
    exact ⟨(lift.trans rest.1).head ⟨actual.2.2.1, inside, actual.2.2.2.1⟩, rest.2⟩

theorem finalUnique {Hook Hook' : Type}
    {watch : Word → Option (Hook × Transfer)} {watch' : Word → Option (Hook' × Transfer)}
    {b exit s calls final calls' final'}
    (left : Run watch b exit s calls final) (right : Run watch' b exit s calls' final') :
    final = final' := by
  obtain ⟨path, stop⟩ := retires left
  obtain ⟨path', stop'⟩ := retires right
  have order := Relation.ReflTransGen.total_of_right_unique
    (fun x y z xy xz => Option.some.inj (xy.2.2.symm.trans xz.2.2)) path path'
  rcases order with forward | backward
  · rcases forward.cases_head with eq | ⟨_, bad, _⟩
    · exact eq
    · exact (bad.2.1 stop).elim
  · rcases backward.cases_head with eq | ⟨_, bad, _⟩
    · exact eq.symm
    · exact (bad.2.1 stop').elim

end Silmaril.Machine.Lemon.Native.Proofs
