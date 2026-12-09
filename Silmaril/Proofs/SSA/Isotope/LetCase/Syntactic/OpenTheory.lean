module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Completeness.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection

/-! # Proofs: transporting primitive theories between closed and open syntax

Packing sends a typed pure interpretation of a substitution-closed closed
instance to a pure substitution instance of it (`openTheory_pack`). Unpacking
sends a closed instance to its typed pure interpretation (`theory_unpack`).
With the open round trip this gives the open refinement iff. An open theory
is reached by packing each typed instance, closing under substitution, and
pulling back along the assembly (`packed_unpack`).
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenTheoryProofs

open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm TypedRelation AbortSequence PureTypedSubst)
open Silmaril.Isotope.LetIter.Semantics.Categorical (envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)
open NativeReflectionProofs (substAll_empty)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

variable {R : TypedRelation Empty Φ τ}

/-- Packing an interpreted instance gives a pure substitution instance. -/
theorem openTheory_pack (hR : SubstClosed pe R) {Γ : Ctx ν τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ} {ρ : ν → Tm Empty Φ m}
    {σ' : Fin n → Tm Empty Φ m} (s : PureEnvSubst pe Γ Γ₀ β δ ρ σ')
    (h : openTheory pe R Γ β a b A) : theory R δ (substAll ρ σ' a) (substAll ρ σ' b) A := by
  rcases h with h | h
  · left
    cases h with
    | interp h₀ _ _ hσ hp =>
      rw [substAll_substAll, substAll_substAll, substAll_empty, substAll_empty]
      exact hR ⟨fun i => s.hasType pe (hσ i), fun i => pure_substAll pe (hp i) s.free_pure s.bound_pure⟩ h₀
  · exact .inr (abortSequence_substAll pe s h)

/-- Unpacking a closed instance gives its typed pure interpretation. -/
theorem theory_unpack {Γ : Ctx ν τ} {k m : Nat} {β₀ : BoundCtx τ k} {δ : BoundCtx τ m}
    {a b : Tm Empty Φ k} {A : τ} {ρ : Empty → Tm ν Φ m} {σ : Fin k → Tm ν Φ m}
    (s : PureEnvSubst pe Γ₀ Γ β₀ δ ρ σ) (h : theory R β₀ a b A)
    (ha : HasType Φ Γ₀ β₀ a A) (hb : HasType Φ Γ₀ β₀ b A) :
    openTheory pe R Γ δ (substAll ρ σ a) (substAll ρ σ b) A := by
  rcases h with h | h
  · left
    rw [PackingProofs.substAll_ext (ρ' := fun x => x.elim) (fun x => x.elim) (fun _ => rfl) a,
      PackingProofs.substAll_ext (ρ' := fun x => x.elim) (fun x => x.elim) (fun _ => rfl) b]
    exact .interp h ha hb s.bound_typed s.bound_pure
  · exact .inr (abortSequence_substAll pe s h)

/-- Packing preserves open refinement, over any free context. -/
theorem pack_refinement {Γ : Ctx ν τ} (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ (openTheory pe R Γ) β a b A) :
    Refinement pe Γ₀ (theory R) (.snoc .nil (envObj M Γ β).obj.ty) (pack Γ a) (pack Γ b) A :=
  refinement_substAll pe (fun s h => openTheory_pack pe hR s h) h (pack_subst pe Γ β)

/-- Over a name-resolved context, refinement of packings is open refinement. -/
theorem refinement_of_pack {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A)
    (h : Refinement pe Γ₀ (theory R) (.snoc .nil (envObj M Γ β).obj.ty) (pack Γ a) (pack Γ b) A) :
    Refinement pe Γ (openTheory pe R Γ) β a b A := by
  have h' : Refinement pe Γ (openTheory pe R Γ) β (unpack Γ n (pack Γ a)) (unpack Γ n (pack Γ b)) A :=
    refinement_substAll_typed pe (fun s h ha hb => theory_unpack (R := R) pe s h ha hb) h
      (unpack_subst pe hΓ β)
  exact (Refinement.equiv (unpack_pack pe hΓ ha).symm).trans
    (h'.trans (Refinement.equiv (unpack_pack pe hΓ hb)))

/-- Over closed syntax, the pullback of a substitution-closed theory is its typed instances. -/
theorem openInstance_nil_iff (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} :
    OpenInstance pe R Γ₀ β a b A ↔ R β a b A ∧ HasType Φ Γ₀ β a A ∧ HasType Φ Γ₀ β b A := by
  constructor
  · intro h
    cases h with
    | interp h₀ ha hb hσ hp =>
      rw [substAll_empty, substAll_empty]
      exact ⟨hR ⟨hσ, hp⟩ h₀, HasType.bsubst hσ ha, HasType.bsubst hσ hb⟩
  · intro ⟨h, ha, hb⟩
    have h' := OpenInstance.interp (pe := pe) (Γ := Γ₀) (β := β) (σ := Tm.bv) h ha hb
      (fun _ => .bv) (fun _ => .bv)
    rwa [substAll_empty, substAll_empty, Tm.bsubst_id, Tm.bsubst_id] at h'

/-- An instance of an open theory refines in the pullback of its packed closure. -/
theorem packed_unpack {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {R' : TypedRelation ν Φ τ} {n : Nat}
    {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : R' β a b A) (ha : HasType Φ Γ β a A)
    (hb : HasType Φ Γ β b A) :
    Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A := by
  have hpa := pack_hasType pe ha
  have hpb := pack_hasType pe hb
  rw [envObj_ty] at hpa hpb
  have hE : ∀ i : Fin 1, HasType Φ Γ β (openAssembleTm Γ n)
      ((BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))).get i) := fun i =>
    Fin.cases (OpenReflectionProofs.openAssemble_hasType hΓ β) (fun j => j.elim0) i
  have hi := OpenInstance.interp (pe := pe) (Γ := Γ) (σ := fun _ => openAssembleTm Γ n)
    (SubstClosure.base (pe := pe) (PackedInstance.pack h ha hb) hpa hpb) hpa hpb hE
    (fun _ => OpenReflectionProofs.openAssemble_pure pe Γ n)
  have hua := (unpack_subst pe hΓ β).hasType pe (pack_hasType pe ha)
  have hub := (unpack_subst pe hΓ β).hasType pe (pack_hasType pe hb)
  exact (Refinement.equiv (unpack_pack pe hΓ ha).symm).trans
    ((Refinement.primitive (Or.inl hi) hua hub).trans (Refinement.equiv (unpack_pack pe hΓ hb)))

/-- Refinement over an open theory is contained in refinement over the pullback
of its packed closure. -/
theorem refinement_packed {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {R' : TypedRelation ν Φ τ}
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Refinement pe Γ (fun β a b A => R' β a b A ∨ AbortSequence Γ β a b A) β a b A) :
    Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A :=
  Refinement.bind (fun h ha hb => h.elim (fun h => packed_unpack pe hΓ h ha hb)
    (fun h => .primitive (Or.inr h) ha hb)) h

end Silmaril.Isotope.LetCase.Syntactic.OpenTheoryProofs
