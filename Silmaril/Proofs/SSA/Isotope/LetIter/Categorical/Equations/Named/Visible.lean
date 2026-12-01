module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible.Defs

open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.NamedContext
  (AllSlotsVisible lookupSlot freeSlots prepend closeTm visible_nil visible_snoc
    lookupSlot_eq_lookup lookupSlot_inj fill_abortEquiv)

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.VisibleProofs

universe w u v r

section Transport

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ν : Type w} [DecidableEq ν]
  {Γ Δ : Ctx ν τ}

/-- Typing depends on the free context only through lookup. -/
public theorem hasType_of_lookup (hl : ∀ x, Γ.lookup x = Δ.lookup x)
    {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (h : HasType Φ Γ β t A) : HasType Φ Δ β t A := by
  induction h with
  | fv h => exact .fv ((hl _).symm.trans h)
  | bv => exact .bv
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | iter _ _ iha ihb => exact .iter iha ihb

variable {ε : Type r} [HasEff Φ ε] {pe : ε}

private theorem equiv_of_lookup (hl : ∀ x, Γ.lookup x = Δ.lookup x)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Equiv pe Γ β a b A) : Equiv pe Δ β a b A := by
  induction h with
  | refl h => exact .refl (hasType_of_lookup hl h)
  | symm _ ih => exact .symm ih
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | iter _ _ iha ihb => exact .iter iha ihb
  | ax law ha hb => exact .ax law (hasType_of_lookup hl ha) (hasType_of_lookup hl hb)
  | uniformity ha hh hp hb hb' _ ih =>
    exact .uniformity (hasType_of_lookup hl ha) (hasType_of_lookup hl hh) hp
      (hasType_of_lookup hl hb) (hasType_of_lookup hl hb') ih

/-- Repaired equations depend on the free context only through lookup. -/
public theorem abortEquiv_of_lookup (hl : ∀ x, Γ.lookup x = Δ.lookup x)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortEquiv pe Γ β a b A) : AbortEquiv pe Δ β a b A := by
  induction h with
  | equiv h => exact .equiv (equiv_of_lookup hl h)
  | primitive law ha hb =>
    cases law with
    | sequence h =>
      exact .primitive (AbortSequence.sequence (hasType_of_lookup hl h))
        (hasType_of_lookup hl ha) (hasType_of_lookup hl hb)
    | unsequence h =>
      exact .primitive (AbortSequence.unsequence (hasType_of_lookup hl h))
        (hasType_of_lookup hl ha) (hasType_of_lookup hl hb)
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | iter _ _ iha ihb => exact .iter iha ihb

end Transport

section Context

variable {ν : Type w} [DecidableEq ν] {τ : Type u}

public theorem lookup_eraseName (x y : ν) (Γ : Ctx ν τ) :
    (eraseName x Γ).lookup y = if y = x then none else Γ.lookup y := by
  induction Γ with
  | nil => simp [eraseName, Ctx.lookup]
  | snoc Γ name A ih =>
    cases name with
    | none => simp [eraseName, Ctx.lookup, ih]
    | some z =>
      by_cases hz : z = x
      · subst hz
        by_cases hy : y = z
        · subst hy
          simp [eraseName, ih]
        · simp [eraseName, Ctx.lookup, ih, hy]
      · by_cases hy : y = z
        · subst hy
          simp [eraseName, Ctx.lookup, hz]
        · simp [eraseName, Ctx.lookup, ih, hz, hy]

public theorem lookup_visibleCtx (Γ : Ctx ν τ) (y : ν) :
    (visibleCtx Γ).lookup y = Γ.lookup y := by
  induction Γ with
  | nil => rfl
  | snoc Γ name A ih =>
    cases name with
    | none => simp [visibleCtx, Ctx.lookup, ih]
    | some x => by_cases hy : y = x <;> simp [visibleCtx, Ctx.lookup, lookup_eraseName, ih, hy]

private theorem distinct_eraseName (x : ν) {Γ : Ctx ν τ} (h : NamesDistinct Γ) :
    NamesDistinct (eraseName x Γ) := by
  induction Γ with
  | nil => trivial
  | snoc Γ name A ih =>
    cases name with
    | none => exact h.elim
    | some z =>
      by_cases hz : z = x
      · simpa [eraseName, hz] using ih h.1
      · simp only [eraseName, hz, ite_false, NamesDistinct]
        exact ⟨ih h.1, by simp [lookup_eraseName, hz, h.2]⟩

private theorem distinct_visibleCtx (Γ : Ctx ν τ) : NamesDistinct (visibleCtx Γ) := by
  induction Γ with
  | nil => trivial
  | snoc Γ name A ih =>
    cases name with
    | none => exact ih
    | some x => exact ⟨distinct_eraseName x ih, by simp [lookup_eraseName]⟩

private theorem visible_of_distinct {Γ : Ctx ν τ} (h : NamesDistinct Γ) : AllSlotsVisible Γ := by
  induction Γ with
  | nil => exact visible_nil
  | snoc Γ name A ih =>
    cases name with
    | none => exact h.elim
    | some x => exact visible_snoc (ih h.1) h.2

/-- Every slot of the factored context is selected by its name. -/
public theorem visibleCtx_visible (Γ : Ctx ν τ) : AllSlotsVisible (visibleCtx Γ) :=
  visible_of_distinct (distinct_visibleCtx Γ)

end Context

section Inhabited

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ν : Type w} [DecidableEq ν]
  {ε : Type r} [HasEff Φ ε] {pe : ε} {Γ : Ctx ν τ}

/-- With every hidden slot inhabited, an all-bound repaired equation between
closed terms reopens in the named context. Visible slots receive their names. -/
public theorem abortEquiv_of_closed (inhabited : HiddenSlotsInhabited Φ pe Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : HasType Φ Γ β a A) (db : HasType Φ Γ β b A)
    (h : AbortEquiv pe (Ctx.nil : Ctx Empty τ) (prepend (freeSlots Γ) β)
      (closeTm Γ a) (closeTm Γ b) A) :
    AbortEquiv pe Γ β a b A := by
  classical
  have slot : ∀ i : Fin Γ.length, ∃ v : Tm ν Φ 0,
      (HasType Φ Γ .nil v ((freeSlots Γ).get i) ∧ Pure pe v) ∧
        ∀ x, lookupSlot x Γ = some i → v = .fv x := by
    intro i
    by_cases named : ∃ x, lookupSlot x Γ = some i
    · obtain ⟨x, hx⟩ := named
      have hl := lookupSlot_eq_lookup x Γ
      rw [hx] at hl
      exact ⟨.fv x, ⟨.fv hl.symm, .fv⟩, fun y hy => by rw [lookupSlot_inj hx hy]⟩
    · obtain ⟨v, hv⟩ := inhabited i fun x hx => named ⟨x, hx⟩
      exact ⟨v, hv, fun x hx => (named ⟨x, hx⟩).elim⟩
  choose fill typed correct using slot
  exact fill_abortEquiv pe fill (fun i => (typed i).1) (fun i => (typed i).2)
    (fun x i hx => correct i x hx) da db h

end Inhabited

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.VisibleProofs
