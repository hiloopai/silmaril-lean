module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeCase.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Packing

/-! # Canonical packing of the native denotation

For the native model (`valueInclusion pe`, `nativeTypeModel pe`) the
environment of a judgment `Γ; β ⊢ t : A` is one variable
`x : ctx Γ × bound β`. The empty free context is `unit`, so every context is
represented, the empty one included.

- `pack_hasType`: `pack Γ t` is a well-typed one-variable term over the
  packed environment.
- `denote_fv_pack`: a free name denotes its projection path `freeVarTm Γ x`.
- Every non-binder derivation step preserves `denote d = [pack t]`:
  `fv`, `bv`, `op`, `unit`, `pair`, `inl`, `inr` and `abort`. The `abort`
  step uses the repaired rule `let₁ a (abort x₀) ~ abort a`.
- `denote_eq_pack_of` and `typingCoherent_of`: `denote d = [pack t]` for every
  derivation, and hence `TypingCoherent`, **conditional** on the three binder
  steps `Task.packLet₁`, `Task.packLet₂` and `Task.packCase`. The right side
  depends only on the term, so any two derivations of one judgment have
  equal denotations.

Coherence is not reflection. Reflection (model satisfaction agrees with
`classLe`) needs the unpacking round trip and is not claimed here.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Derivation Refinement Tm AbortSequence)
open Silmaril.Isotope.LetIter.Semantics.Categorical (ctxObj boundObj envObj ctxLookup freeLookup)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

/-! ## Typing of the paths and of `pack` -/

theorem ctxPathTm_hasType : {Γ : Ctx ν τ} → {x : ν} → {A : τ} → Γ.lookup x = some A →
    HasType Φ Γ₀ (.snoc .nil (ctxObj M Γ).obj.ty) (ctxPathTm Γ x) A
  | .nil, _, _, h => by simp [Ctx.lookup] at h
  | .snoc Γ none _, _, _, h => .let₁ fstTm_hasType (HasType.underBinder (ctxPathTm_hasType (Γ := Γ) h))
  | .snoc Γ (some y) B, x, A, h => by
    by_cases hxy : x = y
    · subst hxy
      have hA : B = A := by simpa [Ctx.lookup] using h
      subst hA
      simp only [ctxPathTm, ite_true]
      exact sndTm_hasType
    · simp only [Ctx.lookup, hxy, ite_false] at h
      simp only [ctxPathTm, hxy, ite_false]
      exact .let₁ fstTm_hasType (HasType.underBinder (ctxPathTm_hasType h))

theorem freeVarTm_hasType {Γ : Ctx ν τ} {n : Nat} (β : BoundCtx τ n) {x : ν} {A : τ}
    (h : Γ.lookup x = some A) :
    HasType Φ Γ₀ (.snoc .nil (envObj M Γ β).obj.ty) (freeVarTm Γ x) A :=
  .let₁ fstTm_hasType (HasType.underBinder (ctxPathTm_hasType pe h))

omit [DecidableEq ν] in
theorem boundVarTm_hasType (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) (i : Fin n) :
    HasType Φ Γ₀ (.snoc .nil (envObj M Γ β).obj.ty) (boundVarTm (Φ := Φ) i) (β.get i) :=
  .let₁ sndTm_hasType (HasType.underBinder (boundLookupTm_hasType pe β i))

/-- **`pack` is well typed** over the packed environment. -/
theorem pack_hasType {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (ht : HasType Φ Γ β t A) :
    HasType Φ Γ₀ (.snoc .nil (envObj M Γ β).obj.ty) (pack Γ t) A :=
  PackingProofs.substAll_hasType ht (fun h => freeVarTm_hasType pe β h)
    (boundVarTm_hasType pe Γ β)

/-- The class of `pack Γ t` for a derivation. -/
@[expose] noncomputable def packHom {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (d : Derivation Φ Γ β t A) : (envObj M Γ β).obj ⟶ (⟨A⟩ : Obj τ Φ pe) :=
  Quotient.mk _ ⟨pack Γ t, pack_hasType pe d.toHasType⟩

/-! ## Free variables -/

theorem ctxLookup_hom : {Γ : Ctx ν τ} → {x : ν} → {A : τ} → (h : Γ.lookup x = some A) →
    (valueInclusion pe).map (ctxLookup M x h) =
      Quotient.mk _ ⟨ctxPathTm Γ x, ctxPathTm_hasType pe h⟩
  | .nil, _, _, h => by simp [Ctx.lookup] at h
  | .snoc Γ none _, x, _, h => by
    change (valueInclusion pe).map (fstValue pe _ _) ≫
      (valueInclusion pe).map (ctxLookup M (Γ := Γ) x h) = _
    rw [ctxLookup_hom (Γ := Γ) h]
    rfl
  | .snoc Γ (some y) B, x, A, h => by
    by_cases hxy : x = y
    · subst hxy
      have hA : B = A := by simpa [Ctx.lookup] using h
      subst hA
      simp only [ctxLookup, ctxPathTm, ite_true]
      exact (congrArg InducedWideCategory.Hom.hom (dite_eq_left rfl)).trans rfl
    · have h' : Γ.lookup x = some A := by simpa [Ctx.lookup, hxy] using h
      simp only [ctxLookup, hxy, dite_false]
      change (valueInclusion pe).map (fstValue pe _ _) ≫
        (valueInclusion pe).map (ctxLookup M (Γ := Γ) x h') = _
      rw [ctxLookup_hom (Γ := Γ) h']
      simp only [ctxPathTm, hxy, ite_false]
      rfl

/-- **A free name denotes its projection path.** -/
theorem denote_fv_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {x : ν} {A : τ}
    (h : Γ.lookup x = some A) :
    denote J M (Derivation.fv (Φ := Φ) (β := β) h) = packHom pe (Derivation.fv (Φ := Φ) (β := β) h) := by
  change (valueInclusion pe).map (fstValue pe _ _) ≫ (valueInclusion pe).map (ctxLookup M x h) = _
  rw [ctxLookup_hom pe h]
  rfl

/-! ## Non-binder steps -/

theorem denote_bv_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {i : Fin n} :
    denote J M (Derivation.bv (Φ := Φ) (Γ := Γ) (β := β) (ι := i)) =
      packHom pe (Derivation.bv (Φ := Φ) (Γ := Γ) (β := β) (ι := i)) :=
  denote_bv pe

theorem denote_unit_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} :
    denote J M (Derivation.unit (Φ := Φ) (Γ := Γ) (β := β)) =
      packHom pe (Derivation.unit (Φ := Φ) (Γ := Γ) (β := β)) :=
  denote_unit pe

theorem denote_op_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n} {f : Φ}
    (ha : Derivation Φ Γ β a (instrSrc f)) (ih : denote J M ha = packHom pe ha) :
    denote J M (.op ha) = packHom pe (.op ha) := by
  rw [denote_op, ih]
  exact Quotient.sound (Refinement.equiv (PackingProofs.let_op pe (pack_hasType pe ha.toHasType)))

theorem denote_inl_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n} {A B : τ}
    (ha : Derivation Φ Γ β a A) (ih : denote J M ha = packHom pe ha) :
    denote J M (.inl (B := B) ha) = packHom pe (.inl (B := B) ha) := by
  rw [denote_inl, ih]
  exact Quotient.sound (Refinement.equiv (PackingProofs.let_inl pe (pack_hasType pe ha.toHasType)))

theorem denote_inr_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {b : Tm ν Φ n} {A B : τ}
    (hb : Derivation Φ Γ β b B) (ih : denote J M hb = packHom pe hb) :
    denote J M (.inr (A := A) hb) = packHom pe (.inr (A := A) hb) := by
  rw [denote_inr, ih]
  exact Quotient.sound (Refinement.equiv (PackingProofs.let_inr pe (pack_hasType pe hb.toHasType)))

theorem denote_abort_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n} {C : τ}
    (ha : Derivation Φ Γ β a empty) (ih : denote J M ha = packHom pe ha) :
    denote J M (.abort (C := C) ha) = packHom pe (.abort (C := C) ha) := by
  rw [denote_abort, ih]
  have hp := pack_hasType pe ha.toHasType
  exact Quotient.sound (Refinement.primitive (AbortSequence.unsequence hp)
    (.let₁ hp (.abort .bv)) (.abort hp))

theorem denote_pair_pack {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A B : τ}
    (ha : Derivation Φ Γ β a A) (hb : Derivation Φ Γ β b B)
    (iha : denote J M ha = packHom pe ha) (ihb : denote J M hb = packHom pe hb) :
    denote J M (.pair ha hb) = packHom pe (.pair ha hb) := by
  rw [denote_pair, iha, ihb]
  exact pair_mk pe (R := envObj M Γ β) (A := nativeObj pe A) (B := nativeObj pe B) _ _

/-! ## Binder steps (open) and the assembled induction -/

/-- The `let₁` step of the packing induction. -/
@[expose] def Task.packLet₁ : Prop :=
  ∀ {ν : Type} [DecidableEq ν] {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n}
    {b : Tm ν Φ (n + 1)} {A B : τ} (ha : Derivation Φ Γ β a A) (hb : Derivation Φ Γ (β.snoc A) b B),
    denote J M ha = packHom pe ha → denote J M hb = packHom pe hb →
      denote J M (.let₁ ha hb) = packHom pe (.let₁ ha hb)

/-- The `let₂` step of the packing induction. -/
@[expose] def Task.packLet₂ : Prop :=
  ∀ {ν : Type} [DecidableEq ν] {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n}
    {c : Tm ν Φ (n + 2)} {A B C : τ} (ha : Derivation Φ Γ β a (product A B))
    (hc : Derivation Φ Γ ((β.snoc A).snoc B) c C),
    denote J M ha = packHom pe ha → denote J M hc = packHom pe hc →
      denote J M (.let₂ ha hc) = packHom pe (.let₂ ha hc)

/-- The `case` step of the packing induction. -/
@[expose] def Task.packCase : Prop :=
  ∀ {ν : Type} [DecidableEq ν] {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {e : Tm ν Φ n}
    {l r : Tm ν Φ (n + 1)} {A B C : τ} (he : Derivation Φ Γ β e (coprod A B))
    (hl : Derivation Φ Γ (β.snoc A) l C) (hr : Derivation Φ Γ (β.snoc B) r C),
    denote J M he = packHom pe he → denote J M hl = packHom pe hl →
      denote J M hr = packHom pe hr → denote J M (.case he hl hr) = packHom pe (.case he hl hr)

/-- **`denote d = [pack t]`**, given the three binder steps. -/
theorem denote_eq_pack_of (h₁ : Task.packLet₁ (τ := τ) (Φ := Φ) pe)
    (h₂ : Task.packLet₂ (τ := τ) (Φ := Φ) pe) (h₃ : Task.packCase (τ := τ) (Φ := Φ) pe)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ} (d : Derivation Φ Γ β t A) :
    denote J M d = packHom pe d := by
  induction d with
  | fv h => exact denote_fv_pack pe h
  | bv => exact denote_bv_pack pe
  | op ha ih => exact denote_op_pack pe ha ih
  | let₁ ha hb iha ihb => exact h₁ ha hb iha ihb
  | unit => exact denote_unit_pack pe
  | pair ha hb iha ihb => exact denote_pair_pack pe ha hb iha ihb
  | let₂ ha hc iha ihc => exact h₂ ha hc iha ihc
  | inl ha ih => exact denote_inl_pack pe ha ih
  | inr hb ih => exact denote_inr_pack pe hb ih
  | case he hl hr ihe ihl ihr => exact h₃ he hl hr ihe ihl ihr
  | abort ha ih => exact denote_abort_pack pe ha ih

/-- **`TypingCoherent`**, given the three binder steps: any two derivations of
one judgment denote the class of the same packed term. -/
theorem typingCoherent_of (h₁ : Task.packLet₁ (τ := τ) (Φ := Φ) pe)
    (h₂ : Task.packLet₂ (τ := τ) (Φ := Φ) pe) (h₃ : Task.packCase (τ := τ) (Φ := Φ) pe) :
    TypingCoherent J M ν Φ :=
  fun d d' => (denote_eq_pack_of pe h₁ h₂ h₃ d).trans (denote_eq_pack_of pe h₁ h₂ h₃ d').symm

end Silmaril.Isotope.LetCase.Syntactic
