module

public import Silmaril.SSA.FixIgnores.HeapExample.Defs
public import Silmaril.SSA.FixIgnores.Thms
import Silmaril.Proofs.SSA.FixIgnores.HeapExample

/-! # An instance of fix-ignores beyond the deterministic case of M9(b) -/

public section

namespace Silmaril.SSA.FixIgnores.HeapExample

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The cell is unique inside a given heap even though it admits different refills. -/
theorem precise : Precise (owns (𝔸 := 𝔸)) :=
  Proofs.precise

/-- Partial typing at the stated invariant. -/
theorem typed : TypLab (.prod invariant invariant) (body (𝔸 := 𝔸)) invariant :=
  Proofs.typed

/-- The one-round equation holds in every frame. -/
theorem premise : AgreeLab (onBack owns body) (hv owns (onBack owns body)) (invariant (𝔸 := 𝔸)) :=
  Proofs.premise

/-- The whole loop ignores the initial contents of the owned cell. -/
theorem equation :
    EqLab (invariant (𝔸 := 𝔸)) (.fix .stoup body) (hv owns (.fix .stoup body)) invariant :=
  Proofs.equation

/-- A numeric cell inhabits the precondition at either argument. -/
theorem start (γ : (model 𝔸).env ctx) (x : (model 𝔸).ty flag) (k : ℕ) :
    cell (addr γ) k ∈ invariant.at γ x :=
  Proofs.start γ x k

/-- Either exit can carry a prescribed numeric heap, with no private names. -/
theorem round (γ : (model 𝔸).env ctx) (x : (model 𝔸).ty flag) (k n : ℕ) :
    (model 𝔸).M.Exits (body.den γ x) (cell (addr γ) k) ∅ (route x) (cell (addr γ) n) :=
  Proofs.round γ x k n

/-- Refills with 0 and 1 give distinct observations even modulo name restriction. -/
theorem nondeterministic (γ : (model 𝔸).env ctx) (x : (model 𝔸).ty flag) (k : ℕ) :
    ¬ (model 𝔸).M.OneOut (body.den γ x) (cell (addr γ) k) :=
  Proofs.nondeterministic γ x k

/-- The deterministic hypothesis of M9(b) is impossible for this body. -/
theorem no_det {m : Mode} {φ : Fx}
    (ht : ValidLab m ((LTyR.prod invariant invariant).set Fx.one)
      (body (𝔸 := 𝔸)) (invariant.set φ)) : ¬ φ.det :=
  Proofs.no_det ht

/-- Starting with the right argument, the loop can return any natural number in the cell. -/
theorem two_rounds (γ : (model 𝔸).env ctx) (k n : ℕ) :
    (model 𝔸).M.ExitsTo ((RTm.fix .stoup body).den γ (.inr .unit)) (cell (addr γ) k)
      (Res.mk ∅ ((.inl .unit : (model 𝔸).ty flag), cell (addr γ) n)) :=
  Proofs.two_rounds γ k n

end Silmaril.SSA.FixIgnores.HeapExample
