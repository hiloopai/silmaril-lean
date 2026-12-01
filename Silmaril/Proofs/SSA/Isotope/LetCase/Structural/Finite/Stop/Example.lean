module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example.ExampleProofs

open LocallyNameless (AbortEquiv)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetSeq.StraightLine.Structural (Log)
open scoped LetSeq.StraightLine.Structural

private abbrev closed : BoundEnv Value (.nil : Context 0) := fun i => i.elim0

private theorem pending_iff (bit : Bool) {r : Except (Call Op) (Value .unit)} {w : Log Empty Op} :
    (r, w) ∈ Tagged.outcomes (prun (haltDerivation bit) closed) ↔
      r = .error ⟨.stop bit, PUnit.unit⟩ ∧ w = 1 := by
  let u : Value (instrSrc (τ := Types) (Op.stop bit)) := PUnit.unit
  obtain ⟨k, hk⟩ : ∃ k, prun (haltDerivation bit) closed =
      ((pendingModel (Φ := Op)).eval (Op.stop bit) u >>= k) :=
    ⟨_, by
      change ((pure u >>= (pendingModel (Φ := Op)).eval (Op.stop bit)) >>= _) = _
      rw [pure_bind]
      rfl⟩
  rw [hk, Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨z, _, _, _, _, _⟩)
    · rcases hc with hc | ⟨y, _⟩
      · obtain ⟨hc, rfl⟩ := Prod.ext_iff.mp hc
        exact ⟨congrArg _ (Except.error.inj hc), rfl⟩
      · exact y.elim
    · exact z.elim
  · rintro ⟨rfl, rfl⟩
    exact .inl ⟨_, rfl, Set.mem_insert _ _⟩

public theorem halt_ne :
    ¬ AbortEquiv false (Γ₀ (α := Empty)) .nil (halt true) (halt false) (.unit : Types) := by
  intro h
  have runs := (abortEquiv_iff_prun (haltDerivation true) (haltDerivation false)).mp h closed
  have mine := (pending_iff true).mpr ⟨rfl, rfl⟩
  rw [runs] at mine
  have calls := Except.error.inj ((pending_iff false).mp mine).1
  cases calls

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example.ExampleProofs
