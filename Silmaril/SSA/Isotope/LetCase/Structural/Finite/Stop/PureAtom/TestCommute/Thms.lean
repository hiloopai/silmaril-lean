module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute

/-! # Reordering independent pure tests with arbitrary continuations

`case_commute` is the native commutation of two independent declared-pure
sum tests `e₁`, `e₂` over the same context. The residual continuations
`a`, `b`, `c` and `d` are arbitrary well-typed terms, so they may make any
requests. They are never inspected; only their two payload slots are
swapped. Effects therefore stay in place on each execution.

The proof is a replay through `e₂`'s known payload:
- a hole form `H` satisfies `H[e₂] = case e₁ (case e₂ a b) (case e₂ c d)`;
- `letBeta`, `caseEta` and `bindLetCase` turn `let z = e₂ in H` into a case
  on `e₂`;
- in each branch the inner scrutinee is the known injection, and case and
  let beta select the residual.

No agreement of residual requests is assumed.

Composition with different terminal spines:
- `twoTests_commute`: with spine leaves, the opposite order `twoTests k₂ k₁`
  is natively `twoTests k₁ k₂` with the payload slots of every spine leaf
  swapped (`swapFill`).
- `commute_iff`: two programs testing two distinct fixed pure keys in either
  order, each with its own terminal request spines, whose arguments may use
  the matched payloads. They are valid-equal exactly when natively equal,
  by `twoTests_commute` and `ControlTree.spine_iff`.

Not covered:
- an explicit enumeration of the full case basis for more than two keys,
  with specialization of each original tree at each leaf;
- reordering across requests. Tests between different requests are not
  hoisted.

The general basis would iterate `case_commute` and `TestTree.case_insert`
along a duplicate-free key list. That iteration is the next step.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Γ : BoundCtx (Ty α) n}

/-- **Native commutation of two independent pure tests.** -/
theorem case_commute {A₁ B₁ A₂ B₂ C : Ty α} {e₁ e₂ : Tm Empty Φ n} (pe₂ : Pure pe e₂)
    (te₁ : HasType Φ Γ₀ Γ e₁ (.coprod A₁ B₁)) (te₂ : HasType Φ Γ₀ Γ e₂ (.coprod A₂ B₂))
    {a b c d : Tm Empty Φ (n + 2)}
    (ta : HasType Φ Γ₀ ((Γ.snoc A₁).snoc A₂) a C) (tb : HasType Φ Γ₀ ((Γ.snoc A₁).snoc B₂) b C)
    (tc : HasType Φ Γ₀ ((Γ.snoc B₁).snoc A₂) c C) (td : HasType Φ Γ₀ ((Γ.snoc B₁).snoc B₂) d C) :
    Equiv pe Γ₀ Γ
      (.case e₁ (.case (e₂.rename Fin.succ) a b) (.case (e₂.rename Fin.succ) c d))
      (.case e₂ (.case (e₁.rename Fin.succ) (a.rename (swapRen Γ A₁ A₂).toFun)
          (c.rename (swapRen Γ B₁ A₂).toFun))
        (.case (e₁.rename Fin.succ) (b.rename (swapRen Γ A₁ B₂).toFun)
          (d.rename (swapRen Γ B₁ B₂).toFun))) C :=
  TestCommuteProofs.case_commute pe₂ te₁ te₂ ta tb tc td

/-- Reordering two tests with spine leaves. -/
theorem twoTests_commute {k₁ k₂ : Query Φ Γ} {A₁ B₁ A₂ B₂ : Ty α}
    (h₁ : instrTrg (τ := Ty α) k₁.op = .coprod A₁ B₁)
    (h₂ : instrTrg (τ := Ty α) k₂.op = .coprod A₂ B₂) (hp₁ : IsPure pe k₁.op) {C : Ty α}
    (G : (twoTests k₂ k₁ h₂ h₁).SpineFill C) :
    Equiv pe Γ₀ Γ ((twoTests k₂ k₁ h₂ h₁).spineTerm G)
      ((twoTests k₁ k₂ h₁ h₂).spineTerm (swapFill k₁ k₂ h₁ h₂ G)) C :=
  TestCommuteProofs.twoTests_commute h₁ h₂ hp₁ G

/-- **Completeness for two pure tests in either order with their own terminal
spines.** -/
theorem commute_iff (hps : PureSum (α := α) (Φ := Φ) pe) {k₁ k₂ : Query Φ Γ} {A₁ B₁ A₂ B₂ : Ty α}
    (h₁ : instrTrg (τ := Ty α) k₁.op = .coprod A₁ B₁)
    (h₂ : instrTrg (τ := Ty α) k₂.op = .coprod A₂ B₂) (hp₁ : IsPure pe k₁.op)
    (hp₂ : IsPure pe k₂.op) (hne : k₁ ≠ k₂) {C : Ty α} (G : (twoTests k₁ k₂ h₁ h₂).SpineFill C)
    (G' : (twoTests k₂ k₁ h₂ h₁).SpineFill C) (hG : (twoTests k₁ k₂ h₁ h₂).SpineOK pe G)
    (hG' : (twoTests k₂ k₁ h₂ h₁).SpineOK pe G') :
    AbortEquiv pe Γ₀ Γ ((twoTests k₁ k₂ h₁ h₂).spineTerm G) ((twoTests k₂ k₁ h₂ h₁).spineTerm G') C ↔
      ValidAt pe ((twoTests k₁ k₂ h₁ h₂).spineDerivation G)
        ((twoTests k₂ k₁ h₂ h₁).spineDerivation G') :=
  TestCommuteProofs.commute_iff hps h₁ h₂ hp₁ hp₂ hne G G' hG hG'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
