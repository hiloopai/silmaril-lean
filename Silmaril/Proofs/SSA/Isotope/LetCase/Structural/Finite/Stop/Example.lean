module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example.ExampleProofs

open LocallyNameless (AbortEquiv)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetSeq.StraightLine.Structural (Log)
open scoped LetSeq.StraightLine.Structural

private abbrev closed : BoundEnv Value (.nil : Context 0) := fun i => i.elim0

private theorem pending_iff (bit : Bool) {r : Except (Call Empty Op) (Value .unit)} {w : Log Empty Op} :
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

public theorem atomReplies : RepliesAtomFree Unit AtomOp := by
  intro f
  cases f <;> exact True.intro

public theorem twoAtoms_atomic : Atomic twoAtoms := fun i => ⟨(), by fin_cases i <;> rfl⟩

public theorem use_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) twoAtoms (useSlot 1) (useSlot 0)
      (.unit : Ty Unit) := by
  intro h
  have runs := (abortEquiv_iff_prun_atomic atomReplies twoAtoms_atomic
    (useDerivation 1) (useDerivation 0)).mp h
  have h1 : twoAtoms.get 1 = .base () := rfl
  have h0 : twoAtoms.get 0 = .base () := rfl
  have mine := (prun_op_pending AtomOp.use (Symbol.var 1 () h1) (atomEnv twoAtoms_atomic)).mpr rfl
  change (_, _) ∈ Tagged.outcomes (prun (useDerivation 1) (atomEnv twoAtoms_atomic)) at mine
  rw [runs] at mine
  have calls := Except.error.inj
    ((prun_op_pending AtomOp.use (Symbol.var 0 () h0) (atomEnv twoAtoms_atomic)).mp mine)
  have values := eq_of_heq (Call.mk.inj calls).2
  have same := symbol_eval_injective twoAtoms_atomic values
  cases same

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example.ExampleProofs
