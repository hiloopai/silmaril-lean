module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Thms

/-! # Total silent return of canonical SC machines -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Semantics.Brookes.Divergence

/-- Every schedule from this control returns the given value after exactly the
indicated number of silent steps. A positive budget requires an enabled step,
and every outgoing step must be silent and consume one unit of the budget. -/
inductive SilentReturn {X A : Type} (m : Machine Store X A) (a : A) : Nat → X → Prop where
  | done {x} (returns : m.inspect x = .inl a) : SilentReturn m a 0 x
  | step {n x} (enabled : ∃ y, m.Steps x .silent y)
      (silent : ∀ {label y}, m.Steps x label y → label = .silent)
      (next : ∀ {label y}, m.Steps x label y → SilentReturn m a n y) :
      SilentReturn m a (n + 1) x

/-- A budget and value witnessing total silent return from the canonical entry. -/
abbrev Lowered.SilentReturn {A : Type} (p : Lowered A) (a : A) (n : Nat) : Prop :=
  Divergence.SilentReturn p.machine a n p.entry

end Silmaril.Isotope.BrookesLetParIter.Divergence
