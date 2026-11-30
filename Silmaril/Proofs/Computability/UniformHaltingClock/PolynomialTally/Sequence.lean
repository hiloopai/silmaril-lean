module

public import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Defs

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally

open Silmaril.Computability.UniformHaltingClock.PolynomialTally
open Silmaril.Semantics.Operational (StepsN)

private theorem evalMap {α L R : Type} (f : Option L → Option R) (stmt : Statement α L)
    (memory : Memory α) (contents : Contents α) :
    (stmt.mapGoto f).eval memory contents = Configuration.mapLabel f (stmt.eval memory contents) := by
  induction stmt generalizing memory contents with
  | push _ _ _ ih | pop _ _ _ ih => exact ih ..
  | branch test _ _ yes no =>
    cases h : test memory <;> simp only [Statement.mapGoto, Statement.eval, h, Bool.cond_false, Bool.cond_true]
    · exact no ..
    · exact yes ..
  | goto => rfl

private theorem mapPath {α L R : Type} {left : Preparation α L} {right : Preparation α R}
    (f : Option L → Option R) (g : L → R) (labelEq : ∀ l, f (some l) = some (g l))
    (codeEq : ∀ l, right.code (g l) = (left.code l).mapGoto f)
    {steps : Nat} {start finish : Configuration α L} (path : StepsN left.Edge steps start finish) :
    StepsN right.Edge steps (Configuration.mapLabel f start) (Configuration.mapLabel f finish) := by
  induction path with
  | nil => exact .nil _
  | @cons _ start _ _ edge _ ih =>
    obtain ⟨label, atLabel, result⟩ := edge
    have atMappedLabel : (Configuration.mapLabel f start).1 = some (g label) :=
      (congrArg f atLabel).trans (labelEq label)
    refine .cons ⟨g label, atMappedLabel, ?_⟩ ih
    rw [codeEq]
    exact (evalMap f _ _ _).trans (congrArg (Configuration.mapLabel f) result)

private theorem append {Cfg : Type} {step : Cfg → Cfg → Prop} {m n : Nat} {a b c : Cfg}
    (before : StepsN step m a b) (after : StepsN step n b c) : StepsN step (m + n) a c := by
  induction before with
  | nil => simpa using after
  | cons move _ ih => simpa [Nat.succ_add] using StepsN.cons move (ih after)

theorem thenPaths {α L R : Type} (left : Preparation α L) (right : Preparation α R)
    {m n : Nat} {initialMemory middleMemory finalMemory : Memory α} {initial middle final : Contents α}
    (prepares : StepsN left.Edge m (some left.entry, initialMemory, initial) (none, middleMemory, middle))
    (continues : StepsN right.Edge n (some right.entry, middleMemory, middle) (none, finalMemory, final)) :
    StepsN (left.then right).Edge (m + n) (some (left.then right).entry, initialMemory, initial)
      (none, finalMemory, final) :=
  append (mapPath (right := left.then right) (fun next => some (next.elim (.inr right.entry) Sum.inl))
    Sum.inl (fun _ => rfl) (fun _ => rfl) prepares)
    (mapPath (right := left.then right) (Option.map Sum.inr) Sum.inr (fun _ => rfl) (fun _ => rfl) continues)

end Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally
