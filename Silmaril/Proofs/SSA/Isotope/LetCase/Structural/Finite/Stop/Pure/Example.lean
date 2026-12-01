module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.Example.ExampleProofs

open LocallyNameless (AbortEquiv Equiv)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetSeq.StraightLine.Structural (Log)

public theorem pureUnit : PureUnit (α := Unit) (Φ := MixedOp) false := by
  intro f hf
  cases f with
  | note => rfl
  | stop => cases hf

public theorem note_abortEquiv :
    AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom noteAtom .unit (.unit : Ty Unit) := by
  have erased : erase false noteAtom = .let₁ (.bv 0) .unit := by
    simp [erase, noteAtom, IsPure, instrEff, HasEff.eff]
  have h := erase_equiv pureUnit noteDerivation.toHasType
  rw [erased] at h
  exact .equiv (h.trans (Equiv.letBeta .bv .bv .unit))

public theorem prunP_note (ρ : BoundEnv (Val Unit) oneAtom) :
    prunP false noteDerivation ρ = pure PUnit.unit := by
  change (pure (ρ 0 : Val Unit (instrSrc (τ := Ty Unit) MixedOp.note)) >>=
    (pureModel (α := Unit) (Φ := MixedOp) false).eval MixedOp.note) = _
  refine (pure_bind (ρ 0 : Val Unit (instrSrc (τ := Ty Unit) MixedOp.note))
    ((pureModel (α := Unit) (Φ := MixedOp) false).eval MixedOp.note)).trans ?_
  have h : IsPure (false : Bool) MixedOp.note ∧ instrTrg (τ := Ty Unit) MixedOp.note = .unit :=
    ⟨rfl, rfl⟩
  exact (dite_eq_left h).trans rfl

private theorem pending_iff (bit : Bool) (ρ : BoundEnv (Val Unit) oneAtom)
    {r : Except (Call Unit MixedOp) (Val Unit .unit)} {w : Log Unit MixedOp} :
    (r, w) ∈ Tagged.outcomes (prunP false (haltDerivation bit) ρ) ↔
      r = .error ⟨.stop bit, PUnit.unit⟩ ∧ w = 1 := by
  rw [prunP_eq_prun (haltDerivation bit)
    (⟨(fun h => by cases h), trivial⟩ : ¬ IsPure (false : Bool) (MixedOp.stop bit) ∧ True)]
  let u : Val Unit (instrSrc (τ := Ty Unit) (MixedOp.stop bit)) := PUnit.unit
  obtain ⟨k, hk⟩ : ∃ k, prun (haltDerivation bit) ρ =
      ((pendingModel (Φ := MixedOp)).eval (MixedOp.stop bit) u >>= k) :=
    ⟨_, by
      change ((pure u >>= (pendingModel (Φ := MixedOp)).eval (MixedOp.stop bit)) >>= _) = _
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

public theorem halt_not_validAt : ¬ ValidAt false (haltDerivation true) (haltDerivation false) := by
  intro h
  let ρ : BoundEnv (Val Unit) oneAtom :=
    fun i => Fin.cases (motive := fun i => Val Unit (oneAtom.get i)) (0 : Nat) (fun j => j.elim0) i
  have mine := (pending_iff true ρ).mpr ⟨rfl, rfl⟩
  rw [prunP_of_validAt pureUnit h ρ] at mine
  have calls := Except.error.inj ((pending_iff false ρ).mp mine).1
  cases calls

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.Example.ExampleProofs
