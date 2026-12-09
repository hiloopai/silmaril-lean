module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.PackingBinders.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeReflection.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.NativeReflection

/-! # Native refinement reflection: soundness and completeness

The native model is the distributive Freyd category `valueInclusion pe` over
`nativeTypeModel pe`, with the refinement order `order pe R` of a primitive
theory `R`. This file proves the native soundness and completeness iff for
**closed syntax**:
- the name universe is `Empty` and the free context is `nil`;
- the bound context `β` is arbitrary, the empty context included;
- the theory `R` is an arbitrary substitution-closed relation.

These are the terms over which the native category is built.

- `envAssembleTm n = pair () (pair (… pair () x_{n-1} …) x₀)` assembles the
  bound variables into the packed environment (`envAssemble_subst`). The
  projection paths cancel against it (`NativeReflectionProofs.boundVar_cancel`).
  Unpacking the packing gives the term back, up to exact LetCase equivalence
  (`NativeReflectionProofs.unpack_bsubst`).
- `pack_refinement`: packing preserves repaired refinement over a
  substitution-closed `R`, by pure substitution of the projection paths
  (`boundVar_subst`). In particular the native model validates `R`
  (`native_validates`).
- `refinement_of_pack`: the transport back. A refinement between packings
  gives the refinement between the original terms, by substituting the
  assembly term and using the round trip.
- **`native_refinement_iff`**: for derivations `da` and `db`,
  `denote da ≤ denote db` in the native model iff
  `Refinement pe Γ₀ (theory R) β a b A`.
- `native_abortEquiv_iff`: `denote da = denote db` iff `AbortEquiv`.
- `native_separating`: these together with `FreydLaws`, `TypingCoherent` and the
  central unit, as one statement.

Not covered:
- **Free names.** Open terms over a nonempty name universe need the theory
  transported to closed one-variable terms, and an assembly term needs every
  free slot named and unshadowed. Neither is assumed here.
- **Arbitrary non-substitution-closed theories.** These, and conservativity
  over the Elgot subclass, are separate statements.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm PureTypedSubst TypedRelation AbortEquiv)
open Silmaril.Isotope.LetIter.Semantics.Categorical (boundObj envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)
open NativeReflectionProofs

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

theorem boundObj_ty : {n : Nat} → (β : BoundCtx τ n) → (boundObj M β).obj.ty = boundProd β
  | 0, .nil => rfl
  | _ + 1, .snoc β A => by
    change product (boundObj M β).obj.ty A = product (boundProd β) A
    rw [boundObj_ty β]

omit [TypeFormers τ] [HasTy Φ τ] in
/-- Over closed syntax, the packing is the bound substitution of the paths. -/
theorem pack_nil {n : Nat} (t : Tm Empty Φ n) : pack Γ₀ t = Tm.bsubst boundVarTm t :=
  substAll_empty _ _ t

/-- The projection paths, as a pure typed substitution into the packed environment. -/
theorem boundVar_subst {n : Nat} (β : BoundCtx τ n) :
    PureTypedSubst pe Γ₀ β (.snoc .nil (envObj M Γ₀ β).obj.ty) (boundVarTm (Φ := Φ)) :=
  ⟨boundVarTm_hasType pe Γ₀ β, boundVarTm_pure pe⟩

/-- The assembled environment, as a pure typed substitution back to the bound context. -/
theorem envAssemble_subst {n : Nat} (β : BoundCtx τ n) :
    PureTypedSubst pe Γ₀ (.snoc .nil (envObj M Γ₀ β).obj.ty) β
      (fun _ => envAssembleTm (Φ := Φ) n) where
  typed i := by
    refine Fin.cases ?_ (fun j => j.elim0) i
    have h := boundAssembleTm_hasType (Φ := Φ) β
    rw [← boundObj_ty (Φ := Φ) pe β] at h
    exact .pair .unit h
  pure _ := .pair .unit (boundAssembleTm_pure (Φ := Φ) pe n)

variable {R : TypedRelation Empty Φ τ}

/-- **Packing preserves refinement** over a substitution-closed theory. -/
theorem pack_refinement (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n}
    {A : τ} (h : Refinement pe Γ₀ (theory R) β a b A) :
    Refinement pe Γ₀ (theory R) (.snoc .nil (envObj M Γ₀ β).obj.ty) (pack Γ₀ a) (pack Γ₀ b) A := by
  rw [pack_nil, pack_nil]
  exact Refinement.bsubst (theory_substClosed pe hR) h (boundVar_subst pe β)

/-- **Transport back**: a refinement between packings is a refinement between
the original terms. -/
theorem refinement_of_pack (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b A)
    (h : Refinement pe Γ₀ (theory R) (.snoc .nil (envObj M Γ₀ β).obj.ty) (pack Γ₀ a) (pack Γ₀ b) A) :
    Refinement pe Γ₀ (theory R) β a b A := by
  have h' := Refinement.bsubst (theory_substClosed pe hR) h (envAssemble_subst pe β)
  rw [pack_nil, pack_nil] at h'
  exact (Refinement.equiv (unpack_bsubst pe ha).symm).trans
    (h'.trans (Refinement.equiv (unpack_bsubst pe hb)))

/-- **Native soundness and completeness of repaired refinement** for closed
syntax and a substitution-closed theory. -/
theorem native_refinement_iff (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    (order pe R (envObj M Γ₀ β).obj ⟨A⟩).le (denote J M da) (denote J M db) ↔
      Refinement pe Γ₀ (theory R) β a b A := by
  rw [denote_eq_pack, denote_eq_pack]
  exact ⟨refinement_of_pack pe hR da.toHasType db.toHasType, pack_refinement pe hR⟩

/-- **The native model validates a substitution-closed theory.** -/
theorem native_validates (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : R β a b A) (da : Derivation Φ Γ₀ β a A)
    (db : Derivation Φ Γ₀ β b A) :
    (order pe R (envObj M Γ₀ β).obj ⟨A⟩).le (denote J M da) (denote J M db) :=
  (native_refinement_iff pe hR da db).2
    (Refinement.primitive (Or.inl h) da.toHasType db.toHasType)

/-- **Native soundness and completeness of repaired equivalence** for closed syntax. -/
theorem native_abortEquiv_iff {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    denote J M da = denote J M db ↔ AbortEquiv pe Γ₀ β a b A := by
  rw [denote_eq_pack, denote_eq_pack, packHom, packHom]
  refine Iff.trans Quotient.eq ?_
  change AbortEquiv pe Γ₀ (.snoc .nil (envObj M Γ₀ β).obj.ty) (pack Γ₀ a) (pack Γ₀ b) A ↔ _
  rw [pack_nil, pack_nil]
  constructor
  · intro h
    have h' := Refinement.bsubst (abortSequence_substClosed pe) h (envAssemble_subst pe β)
    exact (Refinement.equiv (unpack_bsubst pe da.toHasType).symm).trans
      (h'.trans (Refinement.equiv (unpack_bsubst pe db.toHasType)))
  · intro h
    exact Refinement.bsubst (abortSequence_substClosed pe) h (boundVar_subst pe β)

/-- **The native separating model.** For a substitution-closed theory `R`, the
native distributive Freyd category is lawful for the refinement order
(`FreydLaws`), typing-coherent, has a central unit comparison, and its
satisfaction of closed refinements is exactly repaired LetCase refinement. -/
theorem native_separating (hR : SubstClosed pe R) :
    @Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered.FreydLaws (Obj τ Φ pe) _ _ _
        (fun X Y => order pe R X Y) ∧
      Silmaril.Isotope.LetCase.Semantics.Categorical.TypingCoherent J M Empty Φ ∧
      CategoryTheory.FreydCategory.CentralUnit J ∧
      ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
        (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A),
        (order pe R (envObj M Γ₀ β).obj ⟨A⟩).le (denote J M da) (denote J M db) ↔
          Refinement pe Γ₀ (theory R) β a b A :=
  ⟨freydLaws pe hR, typingCoherent pe Empty, valueCentralUnit pe,
    fun da db => native_refinement_iff pe hR da db⟩

end Silmaril.Isotope.LetCase.Syntactic
