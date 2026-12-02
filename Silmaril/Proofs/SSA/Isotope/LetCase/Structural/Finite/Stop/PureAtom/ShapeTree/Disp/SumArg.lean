module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.SumArg.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src

/-! # Proofs for sum-valued pure calls nested in arguments and keys -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumArgExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem s_pure : IsPure (false : Bool) AOp.s := rfl
theorem test2_pure : IsPure (false : Bool) AOp.test2 := rfl
theorem send_eff : ¬ IsPure (false : Bool) AOp.send := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) AOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := AOp) false := by
  intro f hf
  cases f with
  | s => exact ⟨trivial, trivial⟩
  | test2 => exact ⟨trivial, trivial⟩
  | send => exact absurd hf send_eff
  | keep => exact absurd hf keep_eff

abbrev xF : Free AOp (false : Bool) oneAtom (.base ()) := .var 0 () rfl

theorem send_src {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free AOp (false : Bool) Δ boolTy) :
    DispSrc (false : Bool) Δ .unit (sendT v.term) :=
  .req AOp.send v send_eff .unit (fun sh => match sh with
    | .unit => .ret .unit .unit trivial)

theorem keep_src {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free AOp (false : Bool) Δ (.base ())) :
    DispSrc (false : Bool) Δ .unit (keepT v.term) :=
  .req AOp.keep v keep_eff .unit (fun sh => match sh with
    | .unit => .ret .unit .unit trivial)

/-- The bound form: the sum result is inspected at every shape. -/
theorem sendBound_src : DispSrc (false : Bool) oneAtom .unit sendBound :=
  .pureBind AOp.s xF s_trg s_pure (.let₁ (.op .bv) .unit)
    (fun sh => match sh with
      | .inl .unit => send_src (.inl .unit)
      | .inr .unit => send_src (.inr .unit))

/-- **A sum-valued pure call as a request argument** is lifted to a `let`. -/
theorem sendNested_src : DispSrc (false : Bool) oneAtom .unit sendNested :=
  .unbeta (k := sendT (.bv 0)) (.op s_pure .bv) (.op .bv) (.let₁ (.op .bv) .unit) sendBound_src

/-- The test on a reconstructed value of `s(x)`. -/
theorem caseOn_src (v : Free AOp (false : Bool) oneAtom boolTy) :
    DispSrc (false : Bool) oneAtom .unit (.case (.op .test2 v.term) (keepT (.bv 1)) .unit) :=
  .case AOp.test2 v test2_trg test2_pure (.let₁ (.op .bv) .unit) .unit
    (fun sh => match sh with
      | .unit => keep_src xF)
    (fun sh => match sh with
      | .unit => .ret .unit .unit trivial)

/-- **A sum-valued pure call inside a pure test key** is lifted to a `let`. -/
theorem caseNested_src : DispSrc (false : Bool) oneAtom .unit caseNested :=
  .unbeta (k := .case (.op .test2 (.bv 0)) (keepT (.bv 2)) .unit) (.op s_pure .bv) (.op .bv)
    (.case (.op .bv) (.let₁ (.op .bv) .unit) .unit)
    (.pureBind (k := .case (.op .test2 (.bv 0)) (keepT (.bv 2)) .unit) AOp.s xF s_trg s_pure
      (.case (.op .bv) (.let₁ (.op .bv) .unit) .unit)
      (fun sh => match sh with
        | .inl .unit => caseOn_src (.inl .unit)
        | .inr .unit => caseOn_src (.inr .unit)))

/-- Lifting is native equality. -/
theorem sendBound_nested : Equiv (false : Bool) Γ₀ oneAtom sendBound sendNested .unit :=
  Equiv.letBeta (.op s_pure .bv) (.op .bv) (.let₁ (.op .bv) .unit)

/-- **Completeness** for the two programs with nested sum-valued pure calls. -/
theorem complete (d₁ : Derivation AOp Γ₀ oneAtom sendNested .unit)
    (d₂ : Derivation AOp Γ₀ oneAtom caseNested .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom sendNested caseNested .unit ↔ ValidAt false d₁ d₂ :=
  DispSrcProofs.dispSrc_iff pureSum d₁ d₂ sendNested_src caseNested_src

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumArgExample.ExampleProofs
