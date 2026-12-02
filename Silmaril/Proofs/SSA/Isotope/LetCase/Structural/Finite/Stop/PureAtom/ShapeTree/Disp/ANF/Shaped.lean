module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Shaped.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Lift

/-! # Proofs for a declared-pure call with a sum inside a product result -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapedExample.ShapedProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

set_option backward.isDefEq.respectTransparency false

theorem p_pure : IsPure (false : Bool) SOp.p := rfl
theorem k_eff : ¬ IsPure (false : Bool) SOp.k := fun h => by cases h
theorem p_not_prod : ¬ ProdTy (instrTrg (τ := Ty Unit) SOp.p) := fun h => h.2

theorem pureSum : PureSum (α := Unit) (Φ := SOp) false := by
  intro f hf
  cases f with
  | p => exact ⟨trivial, trivial, trivial⟩
  | k => exact absurd hf k_eff

abbrev B : Ty Unit := .base ()
abbrev O : Ty Unit := .coprod .unit (.base ())

def dRetest : Derivation SOp Γ₀ oneAtom retest B :=
  .let₂ (.op .bv) (.let₁ (.op (f := SOp.k) (.bv (ι := 1)))
    (.let₂ (.op (f := SOp.p) (.bv (ι := 3)))
      (.case (A := Ty.unit) (B := B) (.bv (ι := 0)) (.op (f := SOp.k) (.bv (ι := 2)))
        (.op (f := SOp.k) (.bv (ι := 0))))))

def dRetestSame : Derivation SOp Γ₀ oneAtom retestSame B :=
  .let₂ (.op .bv) (.let₁ (.op (f := SOp.k) (.bv (ι := 1)))
    (.case (A := Ty.unit) (B := B) (.bv (ι := 1)) (.op (f := SOp.k) (.bv (ι := 3)))
      (.op (f := SOp.k) (.bv (ι := 0)))))

theorem retest_runs (ch : Choice Unit SOp) (htot : ChoiceTotal false ch)
    (ρ : BoundEnv (CVal Unit SOp) oneAtom) :
    mrun (choiceModel false ch) dRetest ρ = mrun (choiceModel false ch) dRetestSame ρ := by
  obtain ⟨g, hg⟩ := SumPayloadProofs.choice_pure htot SOp.p p_pure
  simp only [mrun, dRetest, dRetestSame, LocallyNameless.Derivation.denote, hg, pure_bind]
  rfl

/-- **A retest after a request reads the whole first answer**, natively up
to repair: obtained from the comparator, whose run premise holds since a
declared-pure call answers alike in every admissible model. -/
theorem retest_equiv : AbortEquiv (false : Bool) Γ₀ oneAtom retest retestSame B :=
  ANFProofs.eff_reflect_count (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) _ rfl dRetest dRetestSame
    (by simp [retest, CtorPure]) (by simp [retestSame, CtorPure])
    (fun ch htot ρ _ => retest_runs ch htot ρ)

section Sep

abbrev in0 : CVal Unit SOp (.base ()) := (Code.input 0 : Code SOp)
abbrev in1 : CVal Unit SOp (.base ()) := (Code.input 1 : Code SOp)
abbrev in2 : CVal Unit SOp (.base ()) := (Code.input 2 : Code SOp)
@[expose] noncomputable def env1 : BoundEnv (CVal Unit SOp) oneAtom := BoundEnv.snoc (fun i => i.elim0) in0
theorem env1_separated : Separated env1 := fun i j _ _ _ _ _ => Subsingleton.elim i j

/-- `p(x)` answers `(1, inr 2)`. -/
abbrev V₀ : CVal Unit SOp PT := (in1, Sum.inr in2)

noncomputable abbrev ch₀ : Choice Unit SOp :=
  SumPayloadProofs.pinChoice (SumPayloadProofs.leftChoice (α := Unit) (Φ := SOp)) SOp.p (encode in0) V₀

theorem ch₀_total : ChoiceTotal false ch₀ :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

theorem eval_p : (choiceModel false ch₀).eval SOp.p in0 = pure V₀ :=
  SumPayloadProofs.eval_choice_sum p_pure p_not_prod _ (SumPayloadProofs.pinChoice_self _ _ _ _)

def dFwd : Derivation SOp Γ₀ oneAtom fwd B :=
  .let₂ (.op .bv) (.case (A := Ty.unit) (B := B) (.bv (ι := 0)) (.op (f := SOp.k) (.bv (ι := 2)))
    (.op (f := SOp.k) (.bv (ι := 0))))

def dFwdA : Derivation SOp Γ₀ oneAtom fwdA B :=
  .let₂ (.op .bv) (.case (A := Ty.unit) (B := B) (.bv (ι := 0)) (.op (f := SOp.k) (.bv (ι := 2)))
    (.op (f := SOp.k) (.bv (ι := 2))))

theorem fwd_run : mrun (choiceModel false ch₀) dFwd env1 = mrun (choiceModel false ch₀) dFwdA env1 → False := by
  intro h
  simp only [mrun, dFwd, dFwdA, LocallyNameless.Derivation.denote] at h
  change (pure in0 >>= (choiceModel false ch₀).eval SOp.p) >>= _ = (pure in0 >>= (choiceModel false ch₀).eval SOp.p) >>= _ at h
  simp only [pure_bind, eval_p] at h
  change (choiceModel false ch₀).eval SOp.k in2 = (choiceModel false ch₀).eval SOp.k in1 at h
  rw [SumPayloadProofs.eval_choice_effectful k_eff, SumPayloadProofs.eval_choice_effectful k_eff] at h
  have h' : (pending SOp.k in2 >>= pure : CObs Unit SOp (CVal Unit SOp (.base ()))) =
      (pending SOp.k in1 >>= pure) := by rw [bind_pure, bind_pure]; exact h
  obtain ⟨-, hx⟩ := ClosureProofs.heads h'
  cases eq_of_heq hx

/-- **A changed nested component separates**: at `p(x) = (1, inr 2)` the
first request is `k(2)` for `fwd` and `k(1)` for `fwdA`. -/
theorem fwd_separates (d₁ : Derivation SOp Γ₀ oneAtom fwd B) (d₂ : Derivation SOp Γ₀ oneAtom fwdA B) :
    ¬ ValidAt false d₁ d₂ := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure ch₀_total) h env1
  have r₁ := ReplyQueryProofs.choiceRuns_of_abortEquiv dFwd d₁ (LocallyNameless.Refinement.refl dFwd.toHasType)
    ch₀ ch₀_total env1 env1_separated
  have r₂ := ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ dFwdA (LocallyNameless.Refinement.refl d₂.toHasType)
    ch₀ ch₀_total env1 env1_separated
  exact fwd_run (r₁.trans (run.trans r₂))

theorem fwd_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom fwd fwdA B :=
  fun hab => fwd_separates dFwd dFwdA (validAt_of_abortEquiv _ _ hab)

end Sep

/-- Completeness for the forwarding pair, from ordinary typings. -/
theorem complete_fwd (d₁ : Derivation SOp Γ₀ oneAtom fwd B) (d₂ : Derivation SOp Γ₀ oneAtom fwdA B) :
    AbortEquiv (false : Bool) Γ₀ oneAtom fwd fwdA B ↔ ValidAt false d₁ d₂ :=
  ANFProofs.typed_iff (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) d₁ d₂

/-- Completeness for the retest pair, from ordinary typings. -/
theorem complete_retest (d₁ : Derivation SOp Γ₀ oneAtom retest B)
    (d₂ : Derivation SOp Γ₀ oneAtom retestSame B) :
    AbortEquiv (false : Bool) Γ₀ oneAtom retest retestSame B ↔ ValidAt false d₁ d₂ :=
  ANFProofs.typed_iff (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) d₁ d₂

theorem retest_valid (d₁ : Derivation SOp Γ₀ oneAtom retest B) (d₂ : Derivation SOp Γ₀ oneAtom retestSame B) :
    ValidAt false d₁ d₂ :=
  (complete_retest d₁ d₂).mp retest_equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapedExample.ShapedProofs
