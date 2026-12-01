module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Thms

/-! # Shared pure calls replay; distinct pure results are observed

`shared` binds `succ a` once and joins it with itself. It is valid-equal to
`join (succ a) (succ a)`, by native replay. Sending `succ a` differs from
sending `a`, and `join` observes the order of its arguments. A pure call runs
to its code without a request.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Example

open LocallyNameless (Equiv)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureAtomic : PureAtomic (α := Unit) (Φ := AtomOp) false := by
  intro f hf
  cases f <;> first | exact ⟨(), rfl⟩ | cases hf

theorem oneAtom_atomic : Atomic oneAtom := fun i => ⟨(), by fin_cases i; rfl⟩

/-- Sharing a pure call is natively the same as repeating it. -/
theorem shared_equiv :
    Equiv false Γ₀ oneAtom shared (join (succ input) (succ input)).term (.base ()) :=
  Equiv.letBeta (.op rfl .bv) callDerivation.toHasType bodyDerivation.toHasType

theorem shared_validAt :
    ValidAt false sharedDerivation (join (succ input) (succ input)).derivation :=
  validAt_of_abortEquiv _ _ (.equiv shared_equiv)

/-- The pure call runs to its code: no request and no log entry. -/
theorem crun_succ (ρ : BoundEnv (CVal Unit AtomOp) oneAtom) :
    crun false (succ input).derivation ρ = pure (Code.app AtomOp.succ (ρ 0)) :=
  crun_free _ ρ

theorem succ_not_validAt : ¬ ValidAt false (succ input).derivation input.derivation := fun h =>
  nomatch (validAt_free_iff pureAtomic oneAtom_atomic _ _).mp h

theorem join_swap_not_validAt :
    ¬ ValidAt false (join input (succ input)).derivation (join (succ input) input).derivation :=
  fun h => by cases (validAt_free_iff pureAtomic oneAtom_atomic _ _).mp h

/-- The request observes its pure argument. -/
theorem send_succ_not_validAt :
    ¬ ValidAt false (sendDerivation (succ input)) (sendDerivation input) := fun h =>
  succ_not_validAt (validAt_of_abortEquiv _ _ (.equiv
    ((validAt_request_iff pureAtomic oneAtom_atomic (g := AtomOp.send) (fun h => by cases h) _ _
      (free_pure _) (free_pure _)).mp h)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Example
