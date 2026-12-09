module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeReflection.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection

/-! # Native reflection for open syntax over the empty primitive theory

The native model interprets a derivation over any free context `Γ` as the
class of its canonical packing (`denote_eq_pack`). This file reads that
packing back for **open syntax**: any name universe `ν`, any bound context
(the empty one included), and a free context `Γ` that is `NameResolved`
(every slot named, each name resolving to its own slot's type).

- `unpack_pack`: substituting the assembled environment
  `pair (ctxAssembleTm Γ) (boundAssembleTm n)` into `pack Γ t` gives `t` back,
  up to exact LetCase equivalence, under every binder of `t`. Free paths
  cancel against the context's names, and bound paths against the bound
  variables. The bound case is the closed cancellation transported along the
  embedding of closed syntax (`equiv_substAll`).
- `pack_subst` and `unpack_subst`: packing and unpacking are typed pure
  environment substitutions, between `Γ, β` and the one-variable packed
  context. Packing needs no hypothesis on `Γ`; unpacking needs
  `NameResolved Γ`.
- **`open_abortEquiv_iff`**: `denote da = denote db` iff
  `AbortEquiv pe Γ β a b A`. The soundness half `denote_eq_of_abortEquiv`
  holds for every context.
- **`open_order_iff`**: the same for the native order of the empty primitive
  theory, `denote da ≤ denote db` iff `AbortEquiv pe Γ β a b A`.

Not covered here:
- **Nonempty primitive theories over open contexts.** A closed primitive
  instance must not be read in `Γ` without a typed pure interpretation, and
  an open theory must be packed instance by instance. That transport is a
  separate statement.
- **Erasing unused slots.** Name resolution is required of every slot,
  including slots the terms never mention.
- **Elgot conservativity**, which is separate from this.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm TypedRelation AbortEquiv)
open Silmaril.Isotope.LetIter.Semantics.Categorical (ctxObj boundObj envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

omit [DecidableEq ν] in
theorem ctxObj_ty : (Γ : Ctx ν τ) → (ctxObj M Γ).obj.ty = ctxProd Γ
  | .nil => rfl
  | .snoc Γ _ A => by
    change product (ctxObj M Γ).obj.ty A = product (ctxProd Γ) A
    rw [ctxObj_ty Γ]

omit [DecidableEq ν] in
theorem envObj_ty (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) :
    (envObj M Γ β).obj.ty = product (ctxProd Γ) (boundProd β) := by
  change product (ctxObj M Γ).obj.ty (boundObj M β).obj.ty = _
  rw [ctxObj_ty, boundObj_ty]

/-- **The open unpacking round trip.** -/
theorem unpack_pack {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ n} {A : τ} (ht : HasType Φ Γ β t A) :
    Eqv pe Γ β (unpack Γ n (pack Γ t)) t A :=
  OpenReflectionProofs.unpack_pack pe hΓ ht

/-- Packing is a typed pure environment substitution into the packed environment. -/
theorem pack_subst (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) :
    PureEnvSubst pe Γ Γ₀ β (.snoc .nil (envObj M Γ β).obj.ty) (freeVarTm (Φ := Φ) Γ) boundVarTm :=
  ⟨fun h => freeVarTm_hasType pe β h, OpenReflectionProofs.freeVarTm_pure pe Γ,
    boundVarTm_hasType pe Γ β, NativeReflectionProofs.boundVarTm_pure pe⟩

/-- Over a name-resolved context, unpacking is a typed pure environment
substitution back to the original context. -/
theorem unpack_subst {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} (β : BoundCtx τ n) :
    PureEnvSubst pe Γ₀ Γ (.snoc .nil (envObj M Γ β).obj.ty) β (fun x => x.elim)
      (fun _ => openAssembleTm (Φ := Φ) Γ n) where
  free_typed {x} _ := x.elim
  free_pure x := x.elim
  bound_typed i := by
    refine Fin.cases ?_ (fun j => j.elim0) i
    have h := OpenReflectionProofs.openAssemble_hasType (Φ := Φ) hΓ β
    rw [← envObj_ty (Φ := Φ) pe Γ β] at h
    exact h
  bound_pure _ := OpenReflectionProofs.openAssemble_pure (Φ := Φ) pe Γ n

/-- **Packing preserves repaired equivalence**, over any free context. -/
theorem pack_abortEquiv {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortEquiv pe Γ β a b A) :
    AbortEquiv pe Γ₀ (.snoc .nil (envObj M Γ β).obj.ty) (pack Γ a) (pack Γ b) A :=
  abortEquiv_substAll pe h (pack_subst pe Γ β)

/-- **Transport back**: over a name-resolved context, repaired equivalence of
packings is repaired equivalence of the terms. -/
theorem abortEquiv_of_pack {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A)
    (h : AbortEquiv pe Γ₀ (.snoc .nil (envObj M Γ β).obj.ty) (pack Γ a) (pack Γ b) A) :
    AbortEquiv pe Γ β a b A :=
  (Refinement.equiv (unpack_pack pe hΓ ha).symm).trans
    ((abortEquiv_substAll pe h (unpack_subst pe hΓ β)).trans
      (Refinement.equiv (unpack_pack pe hΓ hb)))

/-- Soundness of repaired equivalence in the native model, over any free context. -/
theorem denote_eq_of_abortEquiv {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n}
    {A : τ} (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A)
    (h : AbortEquiv pe Γ β a b A) : denote J M da = denote J M db := by
  rw [denote_eq_pack, denote_eq_pack]
  exact Quotient.sound (pack_abortEquiv pe h)

/-- **Native soundness and completeness of repaired equivalence for open
syntax** over a name-resolved free context. -/
theorem open_abortEquiv_iff {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db ↔ AbortEquiv pe Γ β a b A := by
  refine ⟨fun h => ?_, denote_eq_of_abortEquiv pe da db⟩
  rw [denote_eq_pack, denote_eq_pack] at h
  exact abortEquiv_of_pack pe hΓ da.toHasType db.toHasType (Quotient.exact h)

/-- **Native order for the empty primitive theory, for open syntax**: over a
name-resolved free context, `denote da ≤ denote db` iff the terms are
repaired-equivalent. -/
theorem open_order_iff {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    (order pe (fun _ _ _ _ => False) (envObj M Γ β).obj ⟨A⟩).le (denote J M da) (denote J M db) ↔
      AbortEquiv pe Γ β a b A := by
  rw [denote_eq_pack, denote_eq_pack]
  exact ⟨fun h => abortEquiv_of_pack pe hΓ da.toHasType db.toHasType
      (Refinement.monotone (fun h => h.resolve_left id) h),
    fun h => Refinement.monotone (fun h => Or.inr h) (pack_abortEquiv pe h)⟩

end Silmaril.Isotope.LetCase.Syntactic
