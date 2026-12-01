module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.NamedValidity.Closing.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.Effects.Thms
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.NamedValidity.Denotation
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.NamedValidity.Reopening

/-! # Soundness and reflection for addressable LetIter contexts -/

public section

open Silmaril.Isotope.LetIter.LocallyNameless (Tm Derivation HasType AbortEquiv)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v w r u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic

namespace NamedContext

variable {ν : Type w} {τ : Type u} {Φ : Type v}

section Environment

variable {V : Type u₁} [Category.{v₁} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  [TypeFormers τ] (M : TypeModel τ V)

/-- Closing preserves the projection of each original bound index. -/
theorem closeEnv_bound (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) (i : Fin n) :
    (closeEnvIso M Γ β).hom ≫
        boundVar M (Γ := (Ctx.nil : Ctx Empty τ)) (β := prepend (freeSlots Γ) β)
          (boundIndex Γ.length i) ≫
        eqToHom (congrArg M.obj (prepend_get_bound (freeSlots Γ) β i)) =
      boundVar M (Γ := Γ) (β := β) i :=
  DenotationProofs.closeEnv_bound M Γ β i

/-- Closing preserves free lookup at the slot selected by native lookup. -/
theorem closeEnv_free [DecidableEq ν] (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n)
    (x : ν) {A : τ} (h : Γ.lookup x = some A) (i : Fin Γ.length)
    (hi : lookupSlot x Γ = some i) (e : (freeSlots Γ).get i = A) :
    (closeEnvIso M Γ β).hom ≫
        boundVar M (Γ := (Ctx.nil : Ctx Empty τ)) (β := prepend (freeSlots Γ) β)
          (freeIndex i n) ≫
        eqToHom (congrArg M.obj ((prepend_get_free (freeSlots Γ) β i).trans e)) =
      freeLookup M (β := β) x h :=
  DenotationProofs.closeEnv_free M Γ β x h i hi e

end Environment

section Denotation

variable [DecidableEq ν] [TypeFormers τ] [HasTy Φ τ] {Γ : Ctx ν τ}
  {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

/-- Closing preserves denotation under the canonical change of environment. -/
theorem denote_close
    {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (d : Derivation Φ Γ β t A) :
    denote J M d = J.map ((closeEnvIso M Γ β).hom) ≫ denote J M (closeDerivation d) :=
  DenotationProofs.denote_close J M d

theorem denote_eq_iff_closed
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db ↔
      denote J M (closeDerivation da) = denote J M (closeDerivation db) :=
  DenotationProofs.denote_eq_iff_closed J M da db

/-- Coherence for all judgments with empty name type implies coherence for the given name type. -/
theorem typingCoherent_named_of_closing
    (closed : TypingCoherent (ν := Empty) J M Φ) :
    TypingCoherent (ν := ν) J M Φ :=
  DenotationProofs.typingCoherent_named_of_closing J M closed

/-- Coherence for a name type gives coherence for anonymous contexts: a judgment
in the empty free context over `Empty` is one over `ν` with the same
environment object and denotation. -/
theorem typingCoherent_empty_of_named
    (named : TypingCoherent (ν := ν) J M Φ) :
    TypingCoherent (ν := Empty) J M Φ :=
  DenotationProofs.typingCoherent_empty_of_named J M named

/-- A model is typing coherent for one name type exactly when it is for
anonymous contexts, so the closed and named model classes coincide. -/
theorem typingCoherent_iff_empty :
    TypingCoherent (ν := ν) J M Φ ↔ TypingCoherent (ν := Empty) J M Φ :=
  ⟨typingCoherent_empty_of_named J M, typingCoherent_named_of_closing J M⟩

end Denotation

section Reopening

variable [DecidableEq ν] {Γ : Ctx ν τ}

theorem visible_nil : AllSlotsVisible (Ctx.nil : Ctx ν τ) :=
  ReopeningProofs.visible_nil

theorem visible_snoc {x : ν} {A : τ} (visible : AllSlotsVisible Γ) (fresh : Γ.lookup x = none) :
    AllSlotsVisible (.snoc Γ (some x) A) :=
  ReopeningProofs.visible_snoc visible fresh

/-- Every slot in a newest-first indexed context is addressable after naming. -/
theorem nameIndexedSlots_visible (types : List τ) : AllSlotsVisible (nameIndexedSlots types) :=
  ReopeningProofs.nameIndexedSlots_visible types

/-- Chosen slot names agree with every successful native lookup. -/
theorem slotNames_correct {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {x : ν} {i : Fin Γ.length} (h : lookupSlot x Γ = some i) : names i = x :=
  ReopeningProofs.slotNames_correct slots h

theorem slotNames_visible {names : Fin Γ.length → ν} (slots : SlotNames Γ names) :
    AllSlotsVisible Γ :=
  ReopeningProofs.slotNames_visible slots

theorem visible_slotNames (visible : AllSlotsVisible Γ) :
    ∃ names : Fin Γ.length → ν, SlotNames Γ names :=
  ReopeningProofs.visible_slotNames visible

/-- Two names that select the same slot are equal. -/
theorem lookupSlot_inj {x y : ν} {i : Fin Γ.length}
    (hx : lookupSlot x Γ = some i) (hy : lookupSlot y Γ = some i) : x = y :=
  ReopeningProofs.lookupSlot_inj hx hy

/-- Closing undoes reopening on every all-bound term. -/
theorem closeTm_reopenTm {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} (t : Tm Empty Φ (Γ.length + n)) :
    closeTm Γ (reopenTm Γ names t) = t :=
  ReopeningProofs.closeTm_reopenTm slots t

section Effects

variable {ε : Type r} [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε] [HasEff Φ ε]

/-- Closing changes no structural effect. -/
theorem closeTm_effect {n : Nat} (t : Tm ν Φ n) :
    (closeTm Γ t).effect = (t.effect : ε) :=
  ReopeningProofs.closeTm_effect t

omit [DecidableEq ν] in
/-- Reopening substitutes variables and adds no structural effect. -/
theorem reopenTm_effect_le (names : Fin Γ.length → ν) {n : Nat}
    (t : Tm Empty Φ (Γ.length + n)) :
    (reopenTm Γ names t).effect ≤ (t.effect : ε) :=
  ReopeningProofs.reopenTm_effect_le names t

end Effects

variable [TypeFormers τ] [HasTy Φ τ] {ε : Type r} [HasEff Φ ε]

/-- Chosen names recover each typed term from its closing. -/
theorem reopenTm_closeTm {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ} (h : HasType Φ Γ β t A) :
    reopenTm Γ names (closeTm Γ t) = t :=
  ReopeningProofs.reopenTm_closeTm slots h

/-- Reopening a closed typed term gives a typed term in the named context. -/
theorem reopenTm_hasType {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} {β : BoundCtx τ n} {t : Tm Empty Φ (Γ.length + n)} {A : τ}
    (h : HasType Φ (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β) t A) :
    HasType Φ Γ β (reopenTm Γ names t) A :=
  ReopeningProofs.reopenTm_hasType slots h

/-- Reopening by chosen names preserves repaired equations. -/
theorem reopenTm_abortEquiv (pe : ε) {names : Fin Γ.length → ν} (slots : SlotNames Γ names)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ (Γ.length + n)} {A : τ}
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β) a b A) :
    AbortEquiv pe Γ β (reopenTm Γ names a) (reopenTm Γ names b) A :=
  ReopeningProofs.reopenTm_abortEquiv pe slots h

/-- Reopen a typed all-bound repaired equation using pure typed substitution. -/
theorem reopen_abortEquiv (pe : ε) (visible : AllSlotsVisible Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : HasType Φ Γ β a A) (db : HasType Φ Γ β b A)
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β)
      (closeTm Γ a) (closeTm Γ b) A) :
    AbortEquiv pe Γ β a b A :=
  ReopeningProofs.reopen_abortEquiv pe visible da db h

/-- Reopen an all-bound repaired equation by substituting, for each absorbed
slot, a pure term of its type in the named context. A slot selected by a name
must receive that name; a hidden slot may receive any such term. -/
theorem fill_abortEquiv (pe : ε) (fill : Fin Γ.length → Tm ν Φ 0)
    (typed : ∀ i, HasType Φ Γ .nil (fill i) ((freeSlots Γ).get i))
    (pure : ∀ i, LocallyNameless.Pure pe (fill i))
    (correct : ∀ x i, lookupSlot x Γ = some i → fill i = .fv x)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : HasType Φ Γ β a A) (db : HasType Φ Γ β b A)
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β)
      (closeTm Γ a) (closeTm Γ b) A) :
    AbortEquiv pe Γ β a b A :=
  ReopeningProofs.fill_abortEquiv pe fill typed pure correct da db h

end Reopening

end NamedContext

variable {ν : Type w} [DecidableEq ν]
  {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  {Γ : Ctx ν τ} (pe : ε)

/-- Abort equivalence is validity in the locally small model class whenever
native lookup reaches every free slot. The bound context is arbitrary. -/
theorem abortEquiv_iff_repairedNamedLocallySmallValidity (visible : NamedContext.AllSlotsVisible Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    AbortEquiv pe Γ β a b A ↔ RepairedNamedLocallySmallValidity pe da db :=
  NamedContext.DenotationProofs.abortEquiv_iff_repairedNamedLocallySmallValidity pe visible da db

/-- Closing preserves repaired equations at every named context, including
contexts with hidden slots. -/
theorem NamedContext.closeTm_abortEquiv
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A) (h : AbortEquiv pe Γ β a b A) :
    AbortEquiv pe (Ctx.nil : Ctx Empty τ) (NamedContext.prepend (NamedContext.freeSlots Γ) β)
      (NamedContext.closeTm Γ a) (NamedContext.closeTm Γ b) A :=
  NamedContext.DenotationProofs.closeTm_abortEquiv pe ha hb h

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic
