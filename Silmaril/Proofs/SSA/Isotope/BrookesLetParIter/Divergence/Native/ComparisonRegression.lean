module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Regression

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- The exact imported endpoints compare under the same relation as general
proof-relevant typing. -/
theorem imported_eta_equivalent :
    (lower (LetParIter.derivation exactLet) PUnit.unit PUnit.unit).MutuallySimulates
      (lower (LetParIter.derivation exactLoad) PUnit.unit PUnit.unit) := by
  let γ : CtxDen Γ := PUnit.unit
  let ρ : BoundDen β := PUnit.unit
  change (lower (LetParIter.derivation exactLet) γ ρ).MutuallySimulates
    (lower (LetParIter.derivation exactLoad) γ ρ)
  rw [← lowerNative_nativeTyping exactLet, ← lowerNative_nativeTyping exactLoad]
  exact equivalent_letEta (LetParIter.nativeTyping exactLoad) γ ρ

def castEta : Deriv (⊥ : Bool) Γ (.let₁ castLoad HasType.newest) castLoad := .letEta castLoad

theorem nested_cast_eta : Compares castEta :=
  fun γ ρ => equivalent_letEta castLoad γ ρ

def readAgain : HasType Instr Γ (.snoc β Silmaril.unit) (.op (.load false) .unit) word :=
  .op .unit

def writeResult : HasType Instr Γ (.snoc β word) (.op (.store true) (.bv 0)) Silmaril.unit :=
  .op (.sub .bv (.refl word))

def castBind : Deriv (⊥ : Bool) Γ (.let₁ (.let₁ castLoad readAgain) writeResult)
    (.let₁ castLoad (.let₁ readAgain writeResult.underBinder)) :=
  .bindLet castLoad readAgain writeResult

/-- Reassociation compares the actual typed witness for a nested cast,
a second load, and a store of that load's result. -/
theorem nested_cast_bind : Compares castBind :=
  fun γ ρ => equivalent_bindLet castLoad readAgain writeResult γ ρ

def exactUnit : LetIter.LocallyNameless.Derivation Instr Γ β .unit Silmaril.unit := .unit

def pureDoubleCast : HasType Instr Γ β .unit Silmaril.unit :=
  .sub (.sub .unit (.unit Silmaril.unit)) (.refl Silmaril.unit)

def betaCast : Deriv (⊥ : Bool) Γ (.let₁ pureDoubleCast .unit)
    (LetParIter.nativeTyping exactUnit) :=
  .letBeta .unit pureDoubleCast .unit

/-- The imported rule can have two exact endpoints even though its actual
typed transitivity witness passes through a term containing nested casts. -/
theorem imported_cast_middle :
    LetParIter.Equiv (⊥ : Bool) Γ (LetParIter.derivation exactUnit)
      (LetParIter.derivation exactUnit) :=
  .native exactUnit exactUnit ⟨.trans (.symm betaCast) betaCast⟩

theorem nested_cast_beta : Compares betaCast :=
  fun γ ρ => equivalent_letBeta .unit pureDoubleCast .unit γ ρ

def castIdentity : HasType Instr Γ (.snoc β word) (.op .identity (.bv 0)) word :=
  .sub (.op (.sub .bv (.refl word))) (.refl word)

def feedbackBody : HasType Instr Γ (.snoc (.snoc β word) word)
    (.iter .unit (.inl (.bv 1))) word :=
  .iter .unit (.inl (.sub .bv (.refl word)))

def feedbackBeta : Deriv (⊥ : Bool) Γ (.let₁ castIdentity feedbackBody)
    (feedbackBody.instantiate castIdentity) :=
  .letBeta (.op (f := Instr.identity) rfl .bv) castIdentity feedbackBody

/-- Beta compares the derivation obtained by substituting a pure cast beneath
the feedback binder and another cast. -/
theorem cast_beta_under_feedback : Compares feedbackBeta :=
  fun γ ρ => equivalent_letBeta (.op (f := Instr.identity) rfl .bv) castIdentity feedbackBody γ ρ

def loop : HasType Instr Γ β (.iter .unit (.inr .unit)) Silmaril.empty :=
  .iter .unit (.inr .unit)

def silentLoop := lowerNative loop PUnit.unit PUnit.unit

private noncomputable def silentControl : Nat → silentLoop.Control
  | 0 => .inl ()
  | k + 1 => if k % 2 = 0 then .inr ⟨(), .inl ()⟩ else .inr ⟨(), .inr ⟨(), ()⟩⟩

private theorem silent_step (k : Nat) :
    silentLoop.machine.Steps (silentControl k) .silent (silentControl (k + 1)) := by
  cases k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k =>
    by_cases heven : k % 2 = 0
    · have hnext : (k + 1) % 2 ≠ 0 := by omega
      simp only [silentControl, heven, hnext]
      exact ⟨⟨(), .inr ⟨(), ()⟩⟩, ⟨.inr ⟨(), ()⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    · have hnext : (k + 1) % 2 = 0 := by omega
      simp only [silentControl, heven, hnext]
      exact ⟨⟨(), .inl ()⟩, ⟨rfl, rfl⟩, rfl⟩

private noncomputable def silentRun (s : Store) : silentLoop.machine.InfiniteRun silentLoop.entry s where
  control := silentControl
  store _ := s
  label _ := .silent
  starts := rfl
  initialStore := rfl
  steps := silent_step
  realizes _ := rfl

def silentEta := lowerNative (.let₁ loop HasType.newest) PUnit.unit PUnit.unit

/-- An eta wrapper preserves a concrete infinite run with empty visible word. -/
theorem eta_preserves_silent (s : Store) : silentEta.machine.SilentDivergence silentEta.entry s [] :=
  (mutual_observations (equivalent_letEta loop PUnit.unit PUnit.unit)).2.2.2
    s [] ⟨silentRun s, 0, rfl, fun _ _ => rfl⟩

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression
