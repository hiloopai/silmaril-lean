module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Completeness.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeReflection.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Completeness

/-! # Soundness and completeness of closed LetCase refinement against all lawful models

Scope: closed syntax.
- Names are `Empty` and the free context is `nil`.
- The bound context is arbitrary, the empty one included.
- Models are those of `ModelValid`: lawful ordered distributive Freyd models in
  `Type`. They are typing-coherent, have shared tensor comparisons, a central
  unit and pure primitives as value maps, and satisfy `R`. These are exactly
  the hypotheses of direct soundness (`denote_le_of_refinement`), and the
  native model meets all of them.

- `refinement_iff_modelValid`: for a substitution-closed `R`,
  `Refinement pe Γ₀ (theory R) β a b A ↔ ModelValid pe R β a b A`.
- `closure_refinement_iff_modelValid`: for an **arbitrary** `R`,
  `Refinement pe Γ₀ (theory (SubstClosure pe R)) β a b A ↔ ModelValid pe R β a b A`.
  Completeness is for refinement over the saturated theory, the least typed
  pure-substitution closure of `R`. A model satisfies the closure iff it
  satisfies `R` (`closure_valid`, by the direct substitution denotation
  lemma). Refinement over the original `R` is contained in it
  (`refinement_closure_of_refinement`). They coincide when `R` is
  substitution-closed (`refinement_of_refinement_closure`). In general the
  unsaturated relation is only shown sound, not complete.
- Closure facts: `closure_substClosed`, `closure_minimal`, `closure_hasType`.
- Check with a nonempty theory `OpRefinesId f`, a single instance
  `op f x ≤ x`:
  - it is not substitution-closed (`opRefinesId_not_substClosed`);
  - its closure derives `op f t ≤ t` for every pure `t`
    (`opRefinesId_closure_instance`);
  - so every lawful model satisfying the single instance satisfies all of them
    (`opRefinesId_modelValid`).

Not covered here: free-name contexts, and conservativity over the Elgot
subclass.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Refinement Tm PureTypedSubst TypedRelation Pure)
open CompletenessProofs

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## The closure -/

theorem closure_substClosed (R : TypedRelation Empty Φ τ) : SubstClosed pe (SubstClosure pe R) :=
  CompletenessProofs.closure_substClosed pe R

theorem closure_minimal {R R' : TypedRelation Empty Φ τ} (hR' : SubstClosed pe R')
    (hle : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}, R β a b A →
      HasType Φ Γ₀ β a A → HasType Φ Γ₀ β b A → R' β a b A)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ} (h : SubstClosure pe R β a b A) :
    R' β a b A :=
  CompletenessProofs.closure_minimal pe hR' hle h

theorem closure_hasType {R : TypedRelation Empty Φ τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : SubstClosure pe R β a b A) :
    HasType Φ Γ₀ β a A ∧ HasType Φ Γ₀ β b A :=
  CompletenessProofs.closure_hasType pe h

/-- Refinement over `R` is refinement over its closure. -/
theorem refinement_closure_of_refinement {R : TypedRelation Empty Φ τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : Refinement pe Γ₀ (theory R) β a b A) :
    Refinement pe Γ₀ (theory (SubstClosure pe R)) β a b A :=
  Refinement.bind (fun h ha hb => .primitive (h.imp (fun r => .base r ha hb) id) ha hb) h

/-- For a substitution-closed `R`, refinement over the closure is refinement over `R`. -/
theorem refinement_of_refinement_closure {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ (theory (SubstClosure pe R)) β a b A) :
    Refinement pe Γ₀ (theory R) β a b A :=
  Refinement.bind (fun h ha hb =>
    .primitive (h.imp (fun c => closure_minimal pe hR (fun r _ _ => r) c) id) ha hb) h

/-! ## Soundness and completeness -/

/-- **Closed LetCase refinement over a substitution-closed theory is sound and
complete for lawful ordered distributive Freyd models.** -/
theorem refinement_iff_modelValid {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b A) :
    Refinement pe Γ₀ (theory R) β a b A ↔ ModelValid pe R β a b A :=
  CompletenessProofs.refinement_iff_modelValid pe hR ha hb

/-- **Closed LetCase refinement over the substitution closure of an arbitrary
theory is sound and complete for the lawful models satisfying that theory.** -/
theorem closure_refinement_iff_modelValid {R : TypedRelation Empty Φ τ}
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b A) :
    Refinement pe Γ₀ (theory (SubstClosure pe R)) β a b A ↔ ModelValid pe R β a b A :=
  CompletenessProofs.closure_refinement_iff_modelValid pe ha hb

/-! ## A nonempty primitive theory -/

/-- `op f x ≤ x` at one context is not closed under substitution. -/
theorem opRefinesId_not_substClosed (f : Φ) :
    ¬ SubstClosed pe (OpRefinesId (τ := τ) f) := by
  intro h
  have s : PureTypedSubst pe Γ₀ (.snoc .nil (instrSrc f)) ((BoundCtx.nil.snoc (instrSrc f)).snoc (instrSrc f))
      (fun _ => (.bv 1 : Tm Empty Φ 2)) :=
    ⟨fun i => Fin.cases (.bv (ι := 1)) (fun j => j.elim0) i, fun _ => .bv⟩
  have := h s .mk
  cases this

/-- Its closure derives `op f t ≤ t` for every pure `t`, in every bound context. -/
theorem opRefinesId_closure_instance {f : Φ} (hf : (instrTrg f : τ) = instrSrc f) {n : Nat}
    {β : BoundCtx τ n} {t : Tm Empty Φ n} (ht : HasType Φ Γ₀ β t (instrSrc f)) (hpt : Pure pe t) :
    SubstClosure pe (OpRefinesId f) β (.op f t) t (instrSrc f) := by
  have h1 : HasType Φ Γ₀ (.snoc .nil (instrSrc f)) (.op f (.bv 0)) (instrTrg f) := .op .bv
  rw [hf] at h1
  have hbase : SubstClosure pe (OpRefinesId f) (.snoc .nil (instrSrc f)) (.op f (.bv 0)) (.bv 0)
      (instrSrc f) := .base OpRefinesId.mk h1 .bv
  have s : PureTypedSubst pe Γ₀ (.snoc .nil (instrSrc f)) β (fun _ => t) :=
    ⟨fun i => Fin.cases ht (fun j => j.elim0) i, fun _ => hpt⟩
  exact .subst s hbase

/-- **Every lawful model satisfying the single instance `op f x ≤ x` satisfies
`op f t ≤ t` for every pure `t`.** -/
theorem opRefinesId_modelValid {f : Φ} (hf : (instrTrg f : τ) = instrSrc f) {n : Nat}
    {β : BoundCtx τ n} {t : Tm Empty Φ n} (ht : HasType Φ Γ₀ β t (instrSrc f)) (hpt : Pure pe t) :
    ModelValid pe (OpRefinesId f) β (.op f t) t (instrSrc f) := by
  have hop : HasType Φ Γ₀ β (.op f t) (instrTrg f) := .op ht
  rw [hf] at hop
  exact (closure_refinement_iff_modelValid pe hop ht).1
    (.primitive (Or.inl (opRefinesId_closure_instance pe hf ht hpt)) hop ht)

end Silmaril.Isotope.LetCase.Syntactic
