module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Model
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Reuse
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Model

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example.ExampleProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumProofs (orun_of_validAt orun_var orun_op_pure orun_op_effectful orun_case_inl
  orun_case_inr)

public theorem pureSum : PureSum (α := Unit) (Φ := QueryOp) false := by
  intro f hf
  cases f with
  | test => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.unit : Ty Unit) .unit))
  | send => cases hf
  | halt => cases hf

/-- Asking the same declared-pure query again inside its own branch is
natively redundant. -/
public theorem twice_equiv : Equiv false Γ₀ oneAtom twice once .unit := by
  have hq : HasType QueryOp Γ₀ oneAtom query (.coprod .unit .unit) := queryDerivation.toHasType
  have pq : Pure false query := .op (f := QueryOp.test) rfl .bv
  have hM : HasType QueryOp Γ₀ ((oneAtom.snoc (.coprod .unit .unit)).snoc .unit)
      (.case (.bv 1) (.op .send (.bv 3)) (.op .halt .unit)) .unit :=
    .case .bv (.op (f := QueryOp.send) .bv) (.op (f := QueryOp.halt) .unit)
  have hR : HasType QueryOp Γ₀ ((oneAtom.snoc (.coprod .unit .unit)).snoc .unit)
      (.op .halt .unit) .unit := .op (f := QueryOp.halt) .unit
  have known := SumProofs.case_known (pe := false) hM hR
  have slot : HasType QueryOp Γ₀ ((oneAtom.snoc (.coprod .unit .unit)).snoc .unit) (.bv 0) .unit :=
    .bv
  have send3 : HasType QueryOp Γ₀
      (((oneAtom.snoc (.coprod .unit .unit)).snoc .unit).snoc .unit) (.op .send (.bv 3)) .unit :=
    .op (f := QueryOp.send) .bv
  have halt1 : HasType QueryOp Γ₀
      (((oneAtom.snoc (.coprod .unit .unit)).snoc .unit).snoc .unit) (.op .halt .unit) .unit :=
    .op (f := QueryOp.halt) .unit
  have red : Equiv false Γ₀ ((oneAtom.snoc (.coprod .unit .unit)).snoc .unit)
      (.case (.inl (.bv 0)) (.op QueryOp.send (.bv 3)) (.op QueryOp.halt .unit))
      (.op QueryOp.send (.bv 2)) .unit :=
    (Equiv.caseBetaL slot send3 halt1).trans (Equiv.letBeta .bv slot send3)
  have body : Equiv false Γ₀ (oneAtom.snoc (.coprod .unit .unit))
      (.case (.bv 0) (.case (.bv 1) (.op QueryOp.send (.bv 3)) (.op QueryOp.halt .unit))
        (.op QueryOp.halt .unit))
      (.case (.bv 0) (.op QueryOp.send (.bv 2)) (.op QueryOp.halt .unit)) .unit :=
    known.trans (.case (.refl .bv) red (.refl hR))
  have b1 := Equiv.letBeta pq hq body.hasType.1
  have b2 := Equiv.letBeta pq hq body.hasType.2
  exact b1.symm.trans ((Equiv.let₁ (.refl hq) body).trans b2)

/-- In every oracle model the repeated query agrees with the first. -/
public theorem twice_consistent (o : Oracle QueryOp) (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false o twiceDerivation ρ = orun false o onceDerivation ρ :=
  orun_of_validAt pureSum o (validAt_of_abortEquiv _ _ (.equiv twice_equiv)) ρ

private theorem query_run (o : Oracle QueryOp) (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false o queryDerivation ρ =
      pure (if o .test (ρ 0) then Sum.inl PUnit.unit else Sum.inr PUnit.unit) := by
  refine orun_op_pure (pe := false) (f := QueryOp.test) rfl (orun_var 0 rfl ρ) ?_
  change oracleValue o QueryOp.test (Ty.coprod .unit .unit) (ρ 0) = _
  by_cases hb : o QueryOp.test (ρ 0) = true
  · simp only [oracleValue, oracleTagged, id, hb, ite_true]
    rfl
  · simp only [oracleValue, oracleTagged, id, hb]
    rfl

private theorem halt_run (o : Oracle QueryOp) {m : Nat} {β : BoundCtx (Ty Unit) m}
    (σ : BoundEnv (CVal Unit QueryOp) β) :
    orun false o (.op (f := QueryOp.halt) (.unit : LocallyNameless.Derivation QueryOp Γ₀ β _ _)) σ =
      pending QueryOp.halt unitArg :=
  orun_op_effectful (show ¬ IsPure (false : Bool) QueryOp.halt from fun h => by cases h) rfl

/-- The oracle answering `left` collapses the single query to its left branch. -/
public theorem once_left (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false (fun _ _ => true) onceDerivation ρ = pending QueryOp.send (ρ 0) :=
  (orun_case_inl (he := queryDerivation) _ _ ((query_run _ ρ).trans rfl)).trans
    (orun_op_effectful (show ¬ IsPure (false : Bool) QueryOp.send from fun h => by cases h)
      (orun_var 1 rfl _))

/-- The oracle answering `right` collapses it to its right branch. -/
public theorem once_right (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false (fun _ _ => false) onceDerivation ρ = pending QueryOp.halt unitArg :=
  (orun_case_inr (he := queryDerivation) _ _ ((query_run _ ρ).trans rfl)).trans (halt_run _ _)

private theorem send_run (o : Oracle QueryOp) (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false o sendDerivation ρ = pending QueryOp.send (ρ 0) :=
  orun_op_effectful (show ¬ IsPure (false : Bool) QueryOp.send from fun h => by cases h)
    (orun_var 0 rfl ρ)

private abbrev ρ₀ : BoundEnv (CVal Unit QueryOp) oneAtom := fun i =>
  Fin.cases (motive := fun i => CVal Unit QueryOp (oneAtom.get i)) (Code.input 0)
    (fun j => j.elim0) i

/-- Neither branch alone is valid-equal to the query: some oracle takes the
other branch. -/
public theorem once_ne_send : ¬ ValidAt false onceDerivation sendDerivation := by
  intro h
  have runs := (once_right ρ₀).symm.trans
    ((orun_of_validAt pureSum (fun _ _ => false) h ρ₀).trans (send_run _ ρ₀))
  have mine := (MixedProofs.mem_pending (f := QueryOp.halt) (x := unitArg)
    (r := .error ⟨QueryOp.halt, unitArg⟩) (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [runs] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · cases (CCall.mk.inj (Except.error.inj hc)).1
  · cases hc

public theorem once_ne_halt : ¬ ValidAt false onceDerivation haltDerivation := by
  intro h
  have runs := (once_left ρ₀).symm.trans
    ((orun_of_validAt pureSum (fun _ _ => true) h ρ₀).trans (halt_run _ ρ₀))
  have mine := (MixedProofs.mem_pending (f := QueryOp.send) (x := ρ₀ 0)
    (r := .error ⟨QueryOp.send, ρ₀ 0⟩) (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [runs] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · cases (CCall.mk.inj (Except.error.inj hc)).1
  · cases hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example.ExampleProofs
