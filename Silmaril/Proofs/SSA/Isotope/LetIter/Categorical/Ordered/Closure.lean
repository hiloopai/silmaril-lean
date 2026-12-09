module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Closure.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.LocallySmall.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Substitution.Thms

/-! # Proofs: pure substitution closure is sound and complete -/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.ClosureProofs

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless
open LetIter.Semantics.Categorical.Syntactic (SubstClosed repairedTheory)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {R : TypedRelation Empty Φ τ}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem subset {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : R β a b A) (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b A) :
    substClosure pe R β a b A :=
  ⟨n, β, a, b, .bv, h, ha, hb, ⟨fun _ => .bv, fun _ => .bv⟩, (Tm.bsubst_id a).symm,
    (Tm.bsubst_id b).symm⟩

theorem substClosed : SubstClosed pe (substClosure pe R) := by
  rintro n k β δ x y A θ t ⟨m, β', a, b, σ, h, ha, hb, s, rfl, rfl⟩
  exact ⟨m, β', a, b, _, h, ha, hb, s.comp t, Tm.bsubst_comp θ σ a, Tm.bsubst_comp θ σ b⟩

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

/-- A lawful ordered model of `R` satisfies every pure substitution instance. -/
theorem sound (ord : ∀ X Y : C, Preorder (X ⟶ Y)) (laws : letI := ord; Laws C)
    (coh : TypingCoherent (ν := Empty) J M Φ)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    (hR : ∀ {m : Nat} {γ : BoundCtx τ m} {x y : Tm Empty Φ m} {B : τ}, R γ x y B →
      ∀ (dx : Derivation Φ Γ₀ γ x B) (dy : Derivation Φ Γ₀ γ y B),
        (ord _ _).le (denote J M dx) (denote J M dy))
    {n : Nat} {β : BoundCtx τ n} {x y : Tm Empty Φ n} {A : τ} (h : substClosure pe R β x y A)
    (dx : Derivation Φ Γ₀ β x A) (dy : Derivation Φ Γ₀ β y A) :
    (ord _ _).le (denote J M dx) (denote J M dy) := by
  let _ := ord
  obtain ⟨m, β', a, b, σ, hab, ha, hb, s, rfl, rfl⟩ := h
  obtain ⟨da⟩ := Derivation.ofHasType ha
  obtain ⟨db⟩ := Derivation.ofHasType hb
  let ds : DerivSubst (Γ := Γ₀) β' β σ := fun i => (Derivation.ofHasType (s.typed i)).some
  obtain ⟨p, hp, ea⟩ := denote_pure_bsubst J M pureInstr da ds s.pure
  have eb := denote_bsubst J M db ds p hp
  rw [coh dx (da.bsubst ds), coh dy (db.bsubst ds), ea, eb]
  exact laws.comp_mono le_rfl (hR hab da db)

/-- **Soundness and completeness for an arbitrary primitive theory**: refinement
over the pure substitution closure of `R` and `AbortSequence` is exactly ordered
validity in the locally small class of models of `R`. -/
theorem refinement_iff {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    Refinement pe Γ₀ (repairedTheory (substClosure pe R)) β a b A ↔
      OrderedLocallySmallValidity pe R da db := by
  rw [LetIter.Semantics.Categorical.Syntactic.refinement_iff_orderedLocallySmallValidity pe
    (substClosed pe) da db]
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure hR
    exact h J M ord laws coh shared pure (fun hc dx dy => sound pe J M ord laws coh pure hR hc dx dy)
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure hR
    exact h J M ord laws coh shared pure
      (fun r dx dy => hR (subset pe r dx.toHasType dy.toHasType) dx dy)

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.ClosureProofs
