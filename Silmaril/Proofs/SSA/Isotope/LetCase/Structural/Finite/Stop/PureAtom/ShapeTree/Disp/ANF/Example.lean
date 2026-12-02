module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF

/-! # Proofs for ANF programs over nested pure arguments -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFExample.ExampleProofs

theorem send_eff : ¬ IsPure (false : Bool) NOp.send := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) NOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := NOp) false := by
  intro f hf
  cases f with
  | s0 => exact ⟨trivial, trivial⟩
  | s => exact ⟨trivial, trivial⟩
  | t2 => exact ⟨trivial, trivial⟩
  | test => exact ⟨trivial, trivial⟩
  | pp => exact ⟨trivial, trivial⟩
  | send => exact absurd hf send_eff
  | keep => exact absurd hf keep_eff

theorem pureShaped : PureShaped (α := Unit) (Φ := NOp) false := by
  intro f hf
  cases f with
  | s0 => exact .inr ⟨_, _, rfl⟩
  | s => exact .inr ⟨_, _, rfl⟩
  | t2 => exact .inr ⟨_, _, rfl⟩
  | test => exact .inr ⟨_, _, rfl⟩
  | pp => exact .inl (And.intro True.intro True.intro)
  | send => exact absurd hf send_eff
  | keep => exact absurd hf keep_eff

theorem atomic : Atomic oneAtom := fun i => ⟨(), by fin_cases i; rfl⟩

/-- One structural witness per program node; no shape is enumerated by hand. -/
theorem progs_aprog : ∀ i, AProg (false : Bool) oneAtom .unit (progs i)
  | 0 => .req NOp.send send_eff (.call NOp.s rfl (.call NOp.s rfl (.call NOp.s0 rfl (.var 0)))) (.ret .unit)
  | 1 => .destr (.call NOp.pp rfl (.var 0))
      (.test NOp.test rfl rfl (.var 1) (.req NOp.keep keep_eff (.var 1) (.ret .unit)) (.ret .unit))
  | 2 => .test NOp.t2 rfl rfl (.call NOp.s rfl (.call NOp.s0 rfl (.var 0)))
      (.req NOp.keep keep_eff (.var 1) (.ret .unit)) (.ret .unit)

open LocallyNameless (HasType Pure)
open Reply (Γ₀)

/-- The arguments are given by ordinary typings and purity only. -/
theorem nested_aprog : ∀ i, AProg (false : Bool) oneAtom .unit (nested i)
  | 0 => .req NOp.send send_eff (ANFProofs.PExpr.of_typed
      (.case (.op .bv) (.inr .unit) (.inl .unit)) (.case (.op rfl .bv) (.inr .unit) (.inl .unit))) (.ret .unit)
  | 1 => .destr (ANFProofs.PExpr.of_typed (.pair (.op .bv) .bv) (.pair (.op rfl .bv) .bv))
      (.req NOp.send send_eff (.var 1) (.ret .unit))
  | 2 => .req NOp.send send_eff (ANFProofs.PExpr.of_typed
      (.let₁ (.op .bv) (.op .bv)) (.let₁ (.op rfl .bv) (.op rfl .bv))) (.ret .unit)

theorem pureL_typed : HasType NOp Γ₀ oneAtom pureL (.product (.base ()) (.base ())) :=
  .case (.op .bv) (.pair .bv .bv) (.pair .bv .bv)
theorem pureR_typed : HasType NOp Γ₀ oneAtom pureR (.product (.base ()) (.base ())) := .pair .bv .bv
theorem pureL_pure : Pure (false : Bool) pureL := .case (.op rfl .bv) (.pair .bv .bv) (.pair .bv .bv)
theorem pureR_pure : Pure (false : Bool) pureR := .pair .bv .bv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFExample.ExampleProofs
