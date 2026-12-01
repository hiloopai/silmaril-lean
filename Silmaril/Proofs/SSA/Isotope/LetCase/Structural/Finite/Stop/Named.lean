module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.NamedValidity.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.NamedProofs

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation HasType Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical (denote_abortEquiv_of_coherent_shared_tensor)
open LetIter.Semantics.Categorical.Syntactic
  (RepairedNamedLocallySmallValidity RepairedLocallySmallValidity
    abortEquiv_iff_repairedLocallySmallValidity)
open LetIter.Semantics.Categorical.Syntactic.NamedContext
  (lookupSlot freeIndex boundIndex freeSlots prepend lookupSlot_eq_lookup prepend_get_free
    prepend_get_bound closeDerivation denote_eq_iff_closed typingCoherent_named_of_closing
    typingCoherent_empty_of_named)
open scoped LetSeq.StraightLine.Structural

universe w

variable {ν : Type w} [DecidableEq ν] {α Φ : Type} [HasTy Φ (Ty α)] {Γ : Ctx ν (Ty α)}

set_option backward.isDefEq.respectTransparency false

omit [HasTy Φ (Ty α)] in
/-- Closing commutes with the inclusion into LetIter. -/
theorem embed_closeTm {n : Nat} (t : Tm ν Φ n) :
    Morphism.CaseIter.embed (closeTm Γ t) =
      LetIter.Semantics.Categorical.Syntactic.NamedContext.closeTm Γ (Morphism.CaseIter.embed t) := by
  induction t with
  | fv x =>
    cases h : lookupSlot x Γ <;>
      simp [closeTm, LetIter.Semantics.Categorical.Syntactic.NamedContext.closeTm,
        Morphism.CaseIter.embed, h]
  | bv => rfl
  | unit => rfl
  | op _ _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [closeTm, Morphism.CaseIter.embed, ih,
      LetIter.Semantics.Categorical.Syntactic.NamedContext.closeTm]
  | let₁ _ _ iha ihb | pair _ _ iha ihb | let₂ _ _ iha ihb =>
    simp only [closeTm, Morphism.CaseIter.embed, iha, ihb,
      LetIter.Semantics.Categorical.Syntactic.NamedContext.closeTm]
  | case _ _ _ ihe ihl ihr =>
    simp only [closeTm, Morphism.CaseIter.embed, ihe, ihl, ihr,
      LetIter.Semantics.Categorical.Syntactic.NamedContext.closeTm]

private theorem closeHasType_fv {n : Nat} {β : BoundCtx (Ty α) n} {x : ν} {A : Ty α}
    (h : Γ.lookup x = some A) :
    HasType Φ Γ₀ (prepend (freeSlots Γ) β) (closeTm Γ (.fv x : Tm ν Φ n)) A := by
  have slot := (lookupSlot_eq_lookup x Γ).trans h
  cases hs : lookupSlot x Γ with
  | none => simp [hs] at slot
  | some i =>
    have hi : (freeSlots Γ).get i = A := Option.some.inj (by simpa [hs] using slot)
    simp only [closeTm, hs]
    exact ((prepend_get_free (freeSlots Γ) β i).trans hi) ▸ .bv

/-- Closing preserves exact LetCase typing. -/
theorem closeHasType {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm ν Φ n} {A : Ty α}
    (h : HasType Φ Γ β t A) : HasType Φ Γ₀ (prepend (freeSlots Γ) β) (closeTm Γ t) A := by
  induction h with
  | fv h => exact closeHasType_fv h
  | bv => exact (prepend_get_bound (freeSlots Γ) _ _) ▸ .bv
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

/-- Named and closed repaired LetIter validity agree on a judgment and its
closing: the two model classes coincide and closing preserves denotation up
to the canonical environment isomorphism. -/
theorem named_iff_closed {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : LetIter.LocallyNameless.Tm ν Φ n} {A : Ty α}
    (da : LetIter.LocallyNameless.Derivation Φ Γ β a A)
    (db : LetIter.LocallyNameless.Derivation Φ Γ β b A) :
    RepairedNamedLocallySmallValidity false da db ↔
      RepairedLocallySmallValidity false (closeDerivation da) (closeDerivation db) := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
    exact (denote_eq_iff_closed J M da db).mp
      (h J M (typingCoherent_named_of_closing J M coherent) shared pureInstr)
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
    exact (denote_eq_iff_closed J M da db).mpr
      (h J M (typingCoherent_empty_of_named J M coherent) shared pureInstr)

/-- Named validity of LetCase is the ambient repaired relation. -/
theorem namedValid_iff_ambient {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n} {A : Ty α}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) :
    NamedValid d e ↔ Ambient Γ β t u A := by
  obtain ⟨dc⟩ := Derivation.ofHasType (closeHasType d.toHasType)
  obtain ⟨ec⟩ := Derivation.ofHasType (closeHasType e.toHasType)
  unfold NamedValid Ambient
  rw [named_iff_closed, ← abortEquiv_iff_repairedLocallySmallValidity, ← embed_closeTm,
    ← embed_closeTm, ← valid_iff_letIter dc ec, abortEquiv_iff_valid_general dc ec]

/-- Native repaired equations at the named context are sound for named validity. -/
theorem namedValid_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n} {A : Ty α}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A)
    (h : AbortEquiv false Γ β t u A) : NamedValid d e := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
  exact denote_abortEquiv_of_coherent_shared_tensor J M coherent shared pureInstr
    h.toLetIter (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.NamedProofs
