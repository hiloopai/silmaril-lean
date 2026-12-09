module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Ordered.Directed

/-! # A directed primitive inequality in the ordered strong Elgot class

Scope:
- closed syntax, all primitives effectful, purity test `false`;
- types `Ty α`;
- one directed inequality `op lo t ⊑ op hi t` between two new primitives
  `lo, hi : S → T` of the same type, added to any signature `Ψ` (`DirSig`).

The separator is the pending-request trace model of #6781, in the Kleisli
category of nondeterministic tagged traces. It is ordered by inclusion of
outcomes (`TraceModel.traceLaws`: composition, whiskering, copairing and
least-fixed-point iteration are monotone). Every outcome records the operand
and reply of each completed exchange, and may end in a pending request. Every
primitive is answered as a request of itself. `hi` may also behave as `lo`
(`dirModel`).

- `dir_sound`: the trace model satisfies `op lo t ⊑ op hi t`.
- `hi_not_le_lo`: at any operand it distinguishes the reverse, since `hi`
  may report a pending `hi` request.
- `not_valid_reverse`: hence `op hi x ⊑ op lo x` is not valid in the ordered
  strong Elgot class of models of the directed theory.
- `not_refinement_reverse`: by soundness, native LetCase refinement over the
  directed theory does not derive the reverse.

Conservativity at every bound context is proved separately: trace inclusion
reflects native refinement (`Finite.Stop.refinement_iff_valid`). Arbitrary
directed theories, with several inequalities or non-primitive sides, are not
covered.
-/

public section

namespace Silmaril.Isotope.LetCase.Ordered.Directed

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (Derivation HasType Refinement Tm)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open Structural.Finite.Stop (Val Obs)
open scoped LetSeq.StraightLine.Structural

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "Σ'" => DirSig Ψ S T
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α (DirSig Ψ S T)))
local notation "MT" => ofTypeModel (Val α)

/-- The directed step, natively. -/
theorem lo_le_hi {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    (ht : HasType Σ' Γ₀ β t S) :
    Refinement false Γ₀ (caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T))) β (.op .lo t) (.op .hi t) T :=
  .primitive (Or.inl ⟨t, rfl, rfl⟩) (.op ht) (.op ht)

/-- **The trace model satisfies the directed theory.** -/
theorem dir_sound :
    letI := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      embedTheory dirTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy :=
  DirectedProofs.dir_sound

/-- `x : S ⊢ op f x`. -/
abbrev dOp (f : Σ') :
    Derivation Σ' Γ₀ (BoundCtx.nil.snoc (instrSrc (τ := Ty α) f)) (.op f (.bv 0)) (instrTrg f) :=
  .op (.bv (ι := 0))

/-- **The trace model distinguishes the reverse inequality.** -/
theorem hi_not_le_lo (x : Val α S) :
    let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
    ¬ denote JT MT (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .hi)) ≤
      denote JT MT (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .lo)) :=
  DirectedProofs.hi_not_le_lo x

/-- **The reverse inequality is not valid** in the ordered strong Elgot class of
models of the directed theory. -/
theorem not_valid_reverse (x : Val α S) :
    ¬ OrderedLocallySmallValidity false (embedTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
      (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .hi))
      (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .lo)) :=
  DirectedProofs.not_valid_reverse x

/-- **Native refinement does not derive the reverse inequality.** -/
theorem not_refinement_reverse (x : Val α S) :
    ¬ Refinement false Γ₀ (caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
      (BoundCtx.nil.snoc S) (.op .hi (.bv 0)) (.op .lo (.bv 0)) T :=
  DirectedProofs.not_refinement_reverse x

end Silmaril.Isotope.LetCase.Ordered.Directed
