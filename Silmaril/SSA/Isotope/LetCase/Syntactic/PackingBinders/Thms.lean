module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.PackingBinders

/-! # The binder steps of the canonical packing

The environment of a binder body extends the packed environment by one newest
value. Evaluated at the explicit extension `pair (fst x) (pair (snd x) v)`, the
projection paths behave as follows:

- a free path is the old free path at `x`;
- the newest bound path is `v`;
- bound path `j + 1` is the old bound path `j` at `x`.

These are `ext_free`, `ext_bound_zero` and `ext_bound_succ`. The reassociated
pair that the model gives to a `let₁` body, `assoc (pair x v)`, is that
extension (`repack_ext`). `bsubst_substAll` and `substAll_congr` then match the
body's packing with the lifted packing.

- `packLet₁`: the `let₁` step, discharging `Task.packLet₁`.
- `packCase`: the `case` step, discharging `Task.packCase`. After the native
  inverse distributor, each branch is the `let₁` situation under the scrutinee
  binder (`case_repack`, `branch_pack`, `bindCase`).
- `packLet₂`: the `let₂` step, discharging `Task.packLet₂`. The actual
  `envPairHom` repacking is the twice-iterated extension
  `ext (ext x (fst p)) (snd p)` (`let₂_repack`, `let₂Env_ext`). The target
  `let₂ (pack a) …` is matched by `bindPair` and surjective pairing on `p`
  (`let₂_unpack`).
- `denote_eq_pack`: `denote d = [pack t]` for every derivation, with no
  hypotheses.
- `typingCoherent`: **`TypingCoherent` for the native model**, unconditionally.

Typing coherence is not reflection. Relating the model's satisfaction to
`classLe` needs the syntactic unpacking of `pack`, which is not claimed here.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Derivation Refinement Tm)
open Silmaril.Isotope.LetIter.Semantics.Categorical (ctxObj boundObj envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)
open PackingBinderProofs

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

/-- **The `let₁` step of the packing induction.** -/
theorem packLet₁ : Task.packLet₁ (τ := τ) (Φ := Φ) pe := by
  unfold Task.packLet₁
  intro ν _ Γ n β a b A B ha hb iha ihb
  rw [denote_let₁, iha, ihb]
  have hpa := pack_hasType pe ha.toHasType
  have hpb := pack_hasType pe hb.toHasType
  change LetIter.ProofRelevant.Semantics.Categorical.bind J
    (Quotient.mk _ ⟨pack Γ a, hpa⟩ : (envObj M Γ β).obj ⟶ ⟨A⟩)
    (Quotient.mk _ ⟨.let₁ assocTm (Tm.underBinder (pack Γ b)),
      .let₁ assocTm_hasType (HasType.underBinder hpb)⟩ :
        ((envObj M Γ β) ⊗ nativeObj pe A).obj ⟶ ⟨B⟩) = _
  refine (bind_mk pe (R := envObj M Γ β) (A := nativeObj pe A) (B := nativeObj pe B)
    ⟨pack Γ a, hpa⟩ ⟨_, .let₁ assocTm_hasType (HasType.underBinder hpb)⟩).trans ?_
  apply Quotient.sound
  apply Refinement.equiv
  refine .let₁ (.refl hpa) ((let₁_repack pe hpb).trans ?_)
  rw [pack, PackingProofs.bsubst_substAll]
  have hx : HasType Φ (Ctx.nil : Ctx Empty τ) ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc A) (.bv 1)
      (envObj M Γ β).obj.ty := .bv (ι := 1)
  have hv : HasType Φ (Ctx.nil : Ctx Empty τ) ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc A) (.bv 0) A := .bv
  have hQ : HasType Φ (Ctx.nil : Ctx Empty τ) ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc A)
      (repackTm (Φ := Φ)) (envObj M Γ (β.snoc A)).obj.ty :=
    .let₂ (.pair hx hv) (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair .bv (.bv (ι := 2)))))
  have hpQ : LocallyNameless.Pure pe (repackTm (Φ := Φ)) :=
    .let₂ (.pair .bv .bv) (.let₂ .bv (.pair .bv (.pair .bv .bv)))
  have hE := extTm_hasType hx hv
  have hpE := extTm_pure pe (X := (.bv 1 : Tm Empty Φ 2)) (V := .bv 0) .bv .bv
  refine PackingProofs.substAll_congr pe hb.toHasType (fun {x B'} h => ?_) (fun i => ?_)
  · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE (repack_ext pe) (freeVarTm_hasType pe (β.snoc A) h)
    have h₂ := ext_free pe hx hv .bv .bv (ctxPathTm_hasType pe h)
    rw [bsubst_bv_one] at h₂
    exact h₁.trans h₂
  · refine Fin.cases ?_ (fun j => ?_) i
    · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE (repack_ext pe)
        (boundVarTm_hasType pe Γ (β.snoc A) 0)
      exact h₁.trans (ext_bound_zero pe hx hv .bv .bv)
    · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE (repack_ext pe)
        (boundVarTm_hasType pe Γ (β.snoc A) j.succ)
      have h₂ := ext_bound_succ pe hx hv .bv .bv (boundLookupTm_hasType pe β j)
      rw [bsubst_bv_one] at h₂
      exact h₁.trans h₂

/-- A branch body at the repacked environment `assoc (pair x₂ x₀)`, under the
scrutinee binder, is the lifted packing of the branch. -/
theorem branch_pack {ν : Type} [DecidableEq ν] {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {l : Tm ν Φ (n + 1)} {S A C : τ} (hl : HasType Φ Γ (β.snoc A) l C) :
    LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty τ)
      (((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc S).snoc A)
      (Tm.bsubst (fun _ => (.let₂ (.pair (.bv 2) (.bv 0))
        (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) : Tm Empty Φ 3)) (pack Γ l))
      (Tm.underBinder (substAll (fun x => Tm.lift (freeVarTm Γ x)) (Tm.upSub boundVarTm) l)) C := by
  rw [pack, PackingProofs.bsubst_substAll, Tm.underBinder, PackingProofs.rename_substAll]
  let β₃ := ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc S).snoc A
  have hx : HasType Φ (Ctx.nil : Ctx Empty τ) β₃ (.bv 2) (envObj M Γ β).obj.ty := .bv (ι := 2)
  have hv : HasType Φ (Ctx.nil : Ctx Empty τ) β₃ (.bv 0) A := .bv
  have hQ : HasType Φ (Ctx.nil : Ctx Empty τ) β₃ (repackBvTm (Φ := Φ) (n := 2) 2)
      (envObj M Γ (β.snoc A)).obj.ty :=
    .let₂ (.pair hx hv) (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair .bv (.bv (ι := 2)))))
  have hpQ : LocallyNameless.Pure pe (repackBvTm (Φ := Φ) (n := 2) 2) :=
    .let₂ (.pair .bv .bv) (.let₂ .bv (.pair .bv (.pair .bv .bv)))
  have hE := extTm_hasType hx hv
  have hpE := extTm_pure pe (X := (.bv 2 : Tm Empty Φ 3)) (V := .bv 0) .bv .bv
  have hrep := repackBv_ext pe (Φ := Φ) (β := β₃) 2 (C := (ctxObj M Γ).obj.ty)
    (D := (boundObj M β).obj.ty) (A := A) rfl rfl
  refine PackingProofs.substAll_congr pe hl (fun {x B'} h => ?_) (fun i => ?_)
  · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE hrep (freeVarTm_hasType pe (β.snoc A) h)
    have h₂ := ext_free pe hx hv .bv .bv (ctxPathTm_hasType pe h)
    rw [bsubst_bv_two] at h₂
    exact h₁.trans h₂
  · refine Fin.cases ?_ (fun j => ?_) i
    · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE hrep (boundVarTm_hasType pe Γ (β.snoc A) 0)
      exact h₁.trans (ext_bound_zero pe hx hv .bv .bv)
    · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE hrep (boundVarTm_hasType pe Γ (β.snoc A) j.succ)
      have h₂ := ext_bound_succ pe hx hv .bv .bv (boundLookupTm_hasType pe β j)
      rw [bsubst_bv_two] at h₂
      exact h₁.trans h₂

/-- **The `case` step of the packing induction.** -/
theorem packCase : Task.packCase (τ := τ) (Φ := Φ) pe := by
  unfold Task.packCase
  intro ν _ Γ n β e l r A B C he hl hr ihe ihl ihr
  rw [denote_case, ihe, ihl, ihr]
  have hα : ∀ X : τ, (valueInclusion pe).map (LetIter.Semantics.Categorical.envSnocIso M Γ β X).hom =
      (α_ (ctxObj M Γ).obj (boundObj M β).obj (nativeObj pe X).obj).hom :=
    fun X => (associator_comparison pe _ _ _).symm
  rw [hα A, hα B]
  have hpe := pack_hasType pe he.toHasType
  have hpl := pack_hasType pe hl.toHasType
  have hpr := pack_hasType pe hr.toHasType
  have hXl : HasType Φ (Ctx.nil : Ctx Empty τ) (.snoc .nil ((envObj M Γ β) ⊗ nativeObj pe A).obj.ty)
      (.let₁ assocTm (Tm.underBinder (pack Γ l))) C :=
    .let₁ assocTm_hasType (HasType.underBinder hpl)
  have hXr : HasType Φ (Ctx.nil : Ctx Empty τ) (.snoc .nil ((envObj M Γ β) ⊗ nativeObj pe B).obj.ty)
      (.let₁ assocTm (Tm.underBinder (pack Γ r))) C :=
    .let₁ assocTm_hasType (HasType.underBinder hpr)
  refine (bind_mk pe (R := envObj M Γ β) (A := nativeObj pe (coprod A B)) (B := nativeObj pe C)
    ⟨pack Γ e, hpe⟩ ⟨_, .let₁ distInvTm_hasType (HasType.underBinder (descTm_hasType hXl hXr))⟩).trans ?_
  apply Quotient.sound
  apply Refinement.equiv
  have hL := PackingProofs.substAll_hasType hl.toHasType
    (δ := ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc A))
    (fun h => (freeVarTm_hasType pe β h).lift) (PackingProofs.upSub_hasType (boundVarTm_hasType pe Γ β) A)
  have hR := PackingProofs.substAll_hasType hr.toHasType
    (δ := ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc B))
    (fun h => (freeVarTm_hasType pe β h).lift) (PackingProofs.upSub_hasType (boundVarTm_hasType pe Γ β) B)
  have bc := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindCase _ _ _))
    (.case hpe hL hR) (.let₁ hpe (.case .bv (HasType.underBinder hL) (HasType.underBinder hR)))
  refine (LocallyNameless.Equiv.let₁ (.refl hpe) ((case_repack pe hpl hpr).trans
    (LocallyNameless.Equiv.case (.refl .bv) (branch_pack pe hl.toHasType)
      (branch_pack pe hr.toHasType)))).trans bc.symm

/-- **The `let₂` step of the packing induction.** The repacking `envPairHom`
is the twice-iterated extension `ext (ext x (fst p)) (snd p)`. -/
theorem packLet₂ : Task.packLet₂ (τ := τ) (Φ := Φ) pe := by
  unfold Task.packLet₂
  intro ν _ Γ n β a c A B C ha hc iha ihc
  rw [denote_let₂, iha, ihc, map_envPairHom]
  have hpa := pack_hasType pe ha.toHasType
  have hpc := pack_hasType pe hc.toHasType
  have hR : HasType Φ (Ctx.nil : Ctx Empty τ)
      (.snoc .nil ((envObj M Γ β) ⊗ nativeObj pe (product A B)).obj.ty)
      (.let₁ assocTm (Tm.underBinder (leftTm assocInvTm))) (envObj M Γ ((β.snoc A).snoc B)).obj.ty :=
    .let₁ assocTm_hasType (HasType.underBinder (leftTm_hasType assocInvTm_hasType))
  refine (bind_mk pe (R := envObj M Γ β) (A := nativeObj pe (product A B)) (B := nativeObj pe C)
    ⟨pack Γ a, hpa⟩ ⟨_, .let₁ hR (HasType.underBinder hpc)⟩).trans ?_
  apply Quotient.sound
  apply Refinement.equiv
  let E := (envObj M Γ β).obj.ty
  let β₂ := (BoundCtx.nil.snoc E).snoc (product A B)
  have hC' := PackingProofs.substAll_hasType hc.toHasType
    (δ := ((BoundCtx.nil.snoc E).snoc A).snoc B)
    (fun h => (freeVarTm_hasType pe β h).lift.lift)
    (PackingProofs.upSub_hasType (PackingProofs.upSub_hasType (boundVarTm_hasType pe Γ β) A) B)
  have hZ := HasType.underTwoBinders (X := product A B) hC'
  have bp := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindPair _ _))
    (.let₂ hpa hC') (.let₁ hpa (.let₂ (.bv (ι := 0)) hZ))
  refine (LocallyNameless.Equiv.let₁ (.refl hpa) ((let₂_repack pe hpc).trans
    (LocallyNameless.Equiv.trans ?_ (let₂_unpack pe hZ).symm))).trans bp.symm
  rw [inst_inst_underTwoBinders_substAll, pack, PackingProofs.bsubst_substAll]
  have hx : HasType Φ (Ctx.nil : Ctx Empty τ) β₂ (.bv 1) E := .bv (ι := 1)
  have hf : HasType Φ (Ctx.nil : Ctx Empty τ) β₂ (.let₂ (.bv 0) (.bv 1)) A := .let₂ .bv (.bv (ι := 1))
  have hs : HasType Φ (Ctx.nil : Ctx Empty τ) β₂ (.let₂ (.bv 0) (.bv 0)) B := .let₂ .bv .bv
  have hpf : LocallyNameless.Pure pe (.let₂ (.bv 0) (.bv 1) : Tm Empty Φ 2) := .let₂ .bv .bv
  have hps : LocallyNameless.Pure pe (.let₂ (.bv 0) (.bv 0) : Tm Empty Φ 2) := .let₂ .bv .bv
  have hY := extTm_hasType hx hf
  have hpY := extTm_pure pe (X := (.bv 1 : Tm Empty Φ 2)) .bv hpf
  have hE2 := extTm_hasType hY hs
  have hpE2 := extTm_pure pe hpY hps
  have hW : HasType Φ (Ctx.nil : Ctx Empty τ) β₂ (let₂EnvTm (Φ := Φ))
      (envObj M Γ ((β.snoc A).snoc B)).obj.ty :=
    .pair (.let₂ hx (.bv (ι := 1))) (.pair (.pair (.let₂ hx .bv) hf) hs)
  have hpW : LocallyNameless.Pure pe (let₂EnvTm (Φ := Φ)) :=
    .pair (.let₂ .bv .bv) (.pair (.pair (.let₂ .bv .bv) hpf) hps)
  have hext := (let₂Env_ext pe (Φ := Φ) (C := (ctxObj M Γ).obj.ty) (D := (boundObj M β).obj.ty)
    (A := A) (B := B)).symm
  refine PackingProofs.substAll_congr pe hc.toHasType (fun {x B'} h => ?_) (fun i => ?_)
  · rw [unpack_lift_lift]
    have h₁ := bsubst_one_congr pe hW hE2 hpW hpE2 hext (freeVarTm_hasType pe ((β.snoc A).snoc B) h)
    have h₂ := ext_free pe hY hs hpY hps (ctxPathTm_hasType pe h)
    have h₃ := ext_free pe hx hf .bv hpf (ctxPathTm_hasType pe h)
    rw [bsubst_bv_one] at h₃
    exact h₁.trans (h₂.trans h₃)
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · have h₁ := bsubst_one_congr pe hW hE2 hpW hpE2 hext
        (boundVarTm_hasType pe Γ ((β.snoc A).snoc B) 0)
      exact h₁.trans (ext_bound_zero pe hY hs hpY hps)
    · have h₁ := bsubst_one_congr pe hW hE2 hpW hpE2 hext
        (boundVarTm_hasType pe Γ ((β.snoc A).snoc B) (Fin.succ 0))
      have h₂ := ext_bound_succ pe hY hs hpY hps (boundLookupTm_hasType pe (β.snoc A) 0)
      exact h₁.trans (h₂.trans (ext_bound_zero pe hx hf .bv hpf))
    · rw [show Tm.upSub (Tm.upSub (boundVarTm (Φ := Φ))) k.succ.succ =
          Tm.lift (Tm.lift (boundVarTm k)) from rfl, unpack_lift_lift]
      have h₁ := bsubst_one_congr pe hW hE2 hpW hpE2 hext
        (boundVarTm_hasType pe Γ ((β.snoc A).snoc B) k.succ.succ)
      have h₂ := ext_bound_succ pe hY hs hpY hps (boundLookupTm_hasType pe (β.snoc A) k.succ)
      have h₃ := ext_bound_succ pe hx hf .bv hpf (boundLookupTm_hasType pe β k)
      rw [bsubst_bv_one] at h₃
      exact h₁.trans (h₂.trans h₃)

/-! ## The canonical packing theorem and typing coherence -/

/-- **`denote d = [pack t]`** for every derivation of the native model. -/
theorem denote_eq_pack {ν : Type} [DecidableEq ν] {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ n} {A : τ} (d : Derivation Φ Γ β t A) : denote J M d = packHom pe d :=
  denote_eq_pack_of pe (packLet₁ pe) (packLet₂ pe) (packCase pe) d

/-- **Typing coherence of the native model**: any two derivations of one
judgment denote the same morphism. -/
theorem typingCoherent (ν : Type) [DecidableEq ν] :
    Silmaril.Isotope.LetCase.Semantics.Categorical.TypingCoherent J M ν Φ :=
  typingCoherent_of pe (packLet₁ pe) (packLet₂ pe) (packCase pe)

end Silmaril.Isotope.LetCase.Syntactic
