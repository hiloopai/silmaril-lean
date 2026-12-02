module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Inhabited.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Lift

/-! # Proofs for a declared-pure call whose result contains an avoidable `empty` -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InhabitedExample.InhabitedProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

set_option backward.isDefEq.respectTransparency false

theorem g_pure : IsPure (false : Bool) IOp.g := rfl
theorem k_eff : ¬ IsPure (false : Bool) IOp.k := fun h => by cases h
theorem g_not_prod : ¬ ProdTy (instrTrg (τ := Ty Unit) IOp.g) := fun h => h

theorem pureInhabited : PureInhabited (α := Unit) (Φ := IOp) false := by
  intro f hf
  cases f with
  | g => exact ⟨.inr (.atom ())⟩
  | k => exact absurd hf k_eff

theorem not_pureSum : ¬ PureSum (α := Unit) (Φ := IOp) false := fun h => (h IOp.g g_pure).1.2

abbrev B : Ty Unit := .base ()

def dDeadK : Derivation IOp Γ₀ oneAtom deadK B :=
  .case (.op .bv) (.op (f := IOp.k) (.bv (ι := 1))) (.op (f := IOp.k) (.bv (ι := 0)))

def dDeadAbort : Derivation IOp Γ₀ oneAtom deadAbort B :=
  .case (.op .bv) (.let₂ (.bv (ι := 0)) (.abort (.bv (ι := 0)))) (.op (f := IOp.k) (.bv (ι := 0)))

def dLiveX : Derivation IOp Γ₀ oneAtom liveX B :=
  .case (.op .bv) (.op (f := IOp.k) (.bv (ι := 1))) (.op (f := IOp.k) (.bv (ι := 1)))

theorem dead_runs (ch : Choice Unit IOp) (htot : ChoiceTotal false ch) (ρ : BoundEnv (CVal Unit IOp) oneAtom) :
    mrun (choiceModel false ch) dDeadK ρ = mrun (choiceModel false ch) dDeadAbort ρ := by
  obtain ⟨g, hg⟩ := SumPayloadProofs.choice_pure htot IOp.g g_pure
  simp only [mrun, dDeadK, dDeadAbort, LocallyNameless.Derivation.denote, hg, pure_bind]
  generalize g _ = V
  rcases V with ⟨_, e⟩ | a
  · exact e.elim
  · rfl

/-- **The `inl` branch is dead**: its payload contains `empty`, and the
comparator compares only shapes of the inhabited result. -/
theorem dead_equiv : AbortEquiv (false : Bool) Γ₀ oneAtom deadK deadAbort B :=
  ANFProofs.eff_reflect_count pureInhabited _ rfl dDeadK dDeadAbort
    (by simp [deadK, CtorPure]) ⟨trivial, ⟨trivial, .bv⟩, trivial⟩
    (fun ch htot ρ _ => dead_runs ch htot ρ)

section Sep

abbrev in0 : CVal Unit IOp (.base ()) := (Code.input 0 : Code IOp)
abbrev in1 : CVal Unit IOp (.base ()) := (Code.input 1 : Code IOp)
@[expose] noncomputable def env1 : BoundEnv (CVal Unit IOp) oneAtom := BoundEnv.snoc (fun i => i.elim0) in0
theorem env1_separated : Separated env1 := fun i j _ _ _ _ _ => Subsingleton.elim i j

/-- `g(x)` answers `inr 1`. -/
noncomputable abbrev ch₀ : Choice Unit IOp :=
  SumPayloadProofs.pinChoice (ShapeTreeProofs.inhChoice (α := Unit) (Φ := IOp)) IOp.g (encode in0)
    (Sum.inr in1 : CVal Unit IOp GT)

theorem ch₀_total : ChoiceTotal false ch₀ :=
  AdaptiveSumProofs.pin_total (ShapeTreeProofs.inhChoice_total pureInhabited) _ _ _

theorem eval_g : (choiceModel false ch₀).eval IOp.g in0 = pure (Sum.inr in1 : CVal Unit IOp GT) :=
  SumPayloadProofs.eval_choice_sum g_pure g_not_prod _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem live_run : mrun (choiceModel false ch₀) dDeadK env1 = mrun (choiceModel false ch₀) dLiveX env1 → False := by
  intro h
  simp only [mrun, dDeadK, dLiveX, LocallyNameless.Derivation.denote] at h
  change (pure in0 >>= (choiceModel false ch₀).eval IOp.g) >>= _ =
    (pure in0 >>= (choiceModel false ch₀).eval IOp.g) >>= _ at h
  simp only [pure_bind, eval_g] at h
  change (choiceModel false ch₀).eval IOp.k in1 = (choiceModel false ch₀).eval IOp.k in0 at h
  rw [SumPayloadProofs.eval_choice_effectful k_eff, SumPayloadProofs.eval_choice_effectful k_eff] at h
  have h' : (pending IOp.k in1 >>= pure : CObs Unit IOp (CVal Unit IOp (.base ()))) =
      (pending IOp.k in0 >>= pure) := by rw [bind_pure, bind_pure]; exact h
  obtain ⟨-, hx⟩ := ClosureProofs.heads h'
  cases eq_of_heq hx

/-- **The live payload is observed**: at `g(x) = inr 1` the requests are
`k(1)` and `k(x)`. -/
theorem live_separates (d₁ : Derivation IOp Γ₀ oneAtom deadK B) (d₂ : Derivation IOp Γ₀ oneAtom liveX B) :
    ¬ ValidAt false d₁ d₂ := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure ch₀_total) h env1
  have r₁ := ReplyQueryProofs.choiceRuns_of_abortEquiv dDeadK d₁ (LocallyNameless.Refinement.refl dDeadK.toHasType)
    ch₀ ch₀_total env1 env1_separated
  have r₂ := ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ dLiveX (LocallyNameless.Refinement.refl d₂.toHasType)
    ch₀ ch₀_total env1 env1_separated
  exact live_run (r₁.trans (run.trans r₂))

theorem live_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom deadK liveX B :=
  fun hab => live_separates dDeadK dLiveX (validAt_of_abortEquiv _ _ hab)

end Sep

/-- Completeness, from ordinary typings, outside `PureSum`. -/
theorem complete (d₁ : Derivation IOp Γ₀ oneAtom deadK B) (d₂ : Derivation IOp Γ₀ oneAtom liveX B) :
    AbortEquiv (false : Bool) Γ₀ oneAtom deadK liveX B ↔ ValidAt false d₁ d₂ :=
  ANFProofs.typed_iff pureInhabited d₁ d₂

theorem dead_valid (d₁ : Derivation IOp Γ₀ oneAtom deadK B) (d₂ : Derivation IOp Γ₀ oneAtom deadAbort B) :
    ValidAt false d₁ d₂ :=
  validAt_of_abortEquiv d₁ d₂ dead_equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.InhabitedExample.InhabitedProofs
