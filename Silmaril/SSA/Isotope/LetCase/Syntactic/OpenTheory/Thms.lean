module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Completeness.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenTheory

/-! # Native refinement reflection for open syntax and primitive theories

Over a name-resolved free context `Γ`, for any name universe and any bound
context:

- **`open_refinement_iff`**: for a substitution-closed closed theory `R`,
  `denote da ≤ denote db` in the native order of `R` iff
  `Refinement pe Γ (openTheory pe R Γ) β a b A`. The open theory reads an
  instance of `R` in `Γ` only through a typed pure interpretation of its bound
  variables (`OpenInstance`). Soundness (`open_denote_le_of_refinement`) needs
  no hypothesis on `Γ`.
- `openInstance_nil_iff`: over closed syntax the pullback of a
  substitution-closed `R` is its well-typed instances, so the closed
  reflection is the special case `Γ = nil`.
- **Open theories.** An open theory `R'` over names is encoded by packing its
  typed instances (`PackedInstance Γ R'`) and closing under pure substitution.
  Every refinement over `R'` (with abort sequencing) is a refinement over the
  pullback of that closure (`refinement_packed`). So the native model of the
  closure validates `R'` (`native_validates_open`), and its order is
  characterized by `packed_refinement_iff`. As in the closed case, this
  completeness is for the **saturated** open theory. Refinement over `R'`
  itself is only shown to be contained in it.

Not covered: erasing slots that terms never read (`NameResolved` is required of
every slot), validity in all models for open syntax, and Elgot conservativity.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm TypedRelation AbortSequence)
open Silmaril.Isotope.LetIter.Semantics.Categorical (envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

variable {R : TypedRelation Empty Φ τ}

/-- Soundness of open refinement in the native model, over any free context. -/
theorem open_denote_le_of_refinement (hR : SubstClosed pe R) {Γ : Ctx ν τ} {n : Nat}
    {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (da : Derivation Φ Γ β a A)
    (db : Derivation Φ Γ β b A) (h : Refinement pe Γ (openTheory pe R Γ) β a b A) :
    (order pe R (envObj M Γ β).obj ⟨A⟩).le (denote J M da) (denote J M db) := by
  rw [denote_eq_pack, denote_eq_pack]
  exact OpenTheoryProofs.pack_refinement pe hR h

/-- **Native soundness and completeness of refinement for open syntax** over a
name-resolved free context and a substitution-closed theory. -/
theorem open_refinement_iff (hR : SubstClosed pe R) {Γ : Ctx ν τ} (hΓ : NameResolved Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (da : Derivation Φ Γ β a A)
    (db : Derivation Φ Γ β b A) :
    (order pe R (envObj M Γ β).obj ⟨A⟩).le (denote J M da) (denote J M db) ↔
      Refinement pe Γ (openTheory pe R Γ) β a b A := by
  refine ⟨fun h => ?_, open_denote_le_of_refinement pe hR da db⟩
  rw [denote_eq_pack, denote_eq_pack] at h
  exact OpenTheoryProofs.refinement_of_pack pe hΓ da.toHasType db.toHasType h

/-- Over closed syntax, the pullback of a substitution-closed theory is its typed instances. -/
theorem openInstance_nil_iff (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} :
    OpenInstance pe R Γ₀ β a b A ↔ R β a b A ∧ HasType Φ Γ₀ β a A ∧ HasType Φ Γ₀ β b A :=
  OpenTheoryProofs.openInstance_nil_iff pe hR

/-- Refinement over an open theory is refinement over the pullback of the
substitution closure of its packed instances. -/
theorem refinement_packed {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {R' : TypedRelation ν Φ τ}
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Refinement pe Γ (fun β a b A => R' β a b A ∨ AbortSequence Γ β a b A) β a b A) :
    Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A :=
  OpenTheoryProofs.refinement_packed pe hΓ h

/-- **Native completeness for an open theory**, relative to its saturation:
the native order of the packed closure is refinement over its pullback. -/
theorem packed_refinement_iff {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {R' : TypedRelation ν Φ τ}
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (da : Derivation Φ Γ β a A)
    (db : Derivation Φ Γ β b A) :
    (order pe (SubstClosure pe (PackedInstance Γ R')) (envObj M Γ β).obj ⟨A⟩).le
        (denote J M da) (denote J M db) ↔
      Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A :=
  open_refinement_iff pe (closure_substClosed pe _) hΓ da db

/-- **The native model validates an open theory** through its packed closure. -/
theorem native_validates_open {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {R' : TypedRelation ν Φ τ}
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : R' β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    (order pe (SubstClosure pe (PackedInstance Γ R')) (envObj M Γ β).obj ⟨A⟩).le
      (denote J M da) (denote J M db) :=
  (packed_refinement_iff pe hΓ da db).2
    (refinement_packed pe hΓ (.primitive (Or.inl h) da.toHasType db.toHasType))

end Silmaril.Isotope.LetCase.Syntactic
