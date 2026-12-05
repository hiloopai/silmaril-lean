module

public import Silmaril.SSA.Isotope.LetIter.Regroup.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs
import Silmaril.Proofs.SSA.Isotope.LetIter.Regroup

/-! # Regrouping a two-phase loop into one phase per step

**Theorem** (`regroup`). Let `p₁ : S ⊢ B + M` and `p₂ : M ⊢ B + S` be
one-variable terms; they may contain requests, calls, cases or loops. Then
in any context the two-phase loop is natively equal (LetIter `Equiv`, hence
`AbortEquiv`, hence valid in the repaired class) to its phase-split loop:

`iter a (body2 p₁ p₂) ≡ iter (inl a) (body1 p₁ p₂)`.

Each iteration of the left loop runs phase 1 then, unless it exits, phase 2.
Each iteration of the right loop runs one phase. The extra enumeration
component of the state (`S + M`) records which phase is next.

**Derivation** (an equational dinaturality instance, from the LetIter
axioms alone). No observation is involved.
1. Uniformity along the pure map `inl : S → S + M` replaces the two-phase
   loop by `g`. From `S`, `g` runs both phases; from `M` it runs phase 2
   alone, re-entering at `inl`.
2. `g` is the inner iteration of a body `F`. `F` marks phase 1's
   continuation as an inner-loop step and phase 2's as an outer-loop step.
   This uses `fixpoint` twice, case-of-case (`bindCase` and `bindLetCase`)
   and constructor beta. An inner loop started in phase 2 is a single
   phase-2 step.
3. `codiagonal` flattens `iter (iter F)`, and the flattening of `F` is the
   phase-split body, by case-of-case and beta.

**Scope.**
- The phases read only their input, so no captured variables are passed to
  them.
- The phase state is the sum `S + M`. Its enumeration component identifies
  the phase.
- Exactly two phases. Bounded chains of `k` phases are split by iterating
  this construction (`Chain.regroup_equiv` in `Regroup/Chain/Thms.lean`).
-/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Regroup

open Silmaril (coprod)

variable {τ : Type} [TypeFormers τ] {ν Φ ε : Type} [DecidableEq ν] [HasTy Φ τ] [HasEff Φ ε] {pe : ε}
  {Γ : Isotope.Ctx ν τ} {p₁ p₂ : Tm ν Φ 1} {S M B : τ} {m : Nat} {β : BoundCtx τ m} {a : Tm ν Φ m}

/-- **Regrouping**, natively. -/
theorem regroup_equiv (hp₁ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc S) p₁ (coprod B M))
    (hp₂ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M) p₂ (coprod B S)) (ha : HasType Φ Γ β a S) :
    Equiv pe Γ β (.iter a (body2 p₁ p₂ (.bv 0))) (.iter (.inl a) (body1 p₁ p₂ (.bv 0))) B :=
  regroup hp₁ hp₂ ha

/-- **Regrouping**, as repaired equivalence. -/
theorem regroup_abortEquiv (hp₁ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc S) p₁ (coprod B M))
    (hp₂ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M) p₂ (coprod B S)) (ha : HasType Φ Γ β a S) :
    AbortEquiv pe Γ β (.iter a (body2 p₁ p₂ (.bv 0))) (.iter (.inl a) (body1 p₁ p₂ (.bv 0))) B :=
  .equiv (regroup hp₁ hp₂ ha)

end Silmaril.Isotope.LetIter.LocallyNameless.Regroup
