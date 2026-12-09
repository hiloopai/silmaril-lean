module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Tensor.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Iteration.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Denotation.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.Reification.Thms
public import Silmaril.SSA.Thesis.SyntacticCategory.Packing.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.Validity.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms

/-! # Proofs: the refinement order on repaired syntactic homs -/

public section

universe u

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.OrderedProofs

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless (AbortEquiv AbortSequence PureTypedSubst Refinement
  TypedRelation Tm)
open Silmaril.Thesis.LambdaIter (Sig)
open Silmaril.Thesis.LambdaIter.Syn (SynCat ind)
open Silmaril.Thesis.LambdaIter.Syn.SynCat

variable {τ Φ ε : Type u} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

local notation "ThesisTm" => Thesis.LambdaIter.LocallyNameless.Tm
local notation "toThesisCtx" => Bridge.BoundCtx.toThesis
local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

local instance orderedProofThesisTypeFormers : Thesis.LambdaIter.TypeFormers τ :=
  Bridge.thesisTypeFormers τ
local instance orderedProofThesisHasTy : Thesis.LambdaIter.HasTy Φ τ :=
  Bridge.thesisHasTy Φ τ
local instance orderedProofThesisHasEff : Thesis.LambdaIter.HasEff Φ ε :=
  Bridge.thesisHasEff Φ ε

variable (pe : ε) {R : TypedRelation Empty Φ τ}

local notation "modelSig" => signature (τ := τ) (Φ := Φ) pe
local notation "classOf" "(" P "," Q ")" =>
  repairedHomClass (τ := τ) (Φ := Φ) pe (X := P) (Y := Q)
local notation "P" => repairedProjection (τ := τ) (Φ := Φ) pe

/-- The repaired theory is closed under pure substitution when `R` is. -/
theorem repairedTheory_substClosed (hR : SubstClosed pe R) : SubstClosed pe (repairedTheory R) :=
  fun s h => h.elim (fun r => Or.inl (hR s r)) (fun a => Or.inr (a.bsubst s.typed))

theorem le_bsubst (hR : SubstClosed pe R) {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {a b : Tm Empty Φ n} {A : τ} {σ : Fin n → Tm Empty Φ m}
    (h : Refinement pe Γ₀ (repairedTheory R) β a b A) (s : PureTypedSubst pe Γ₀ β δ σ) :
    Refinement pe Γ₀ (repairedTheory R) δ (Tm.bsubst σ a) (Tm.bsubst σ b) A :=
  Refinement.bsubst (repairedTheory_substClosed pe hR) h s

theorem le_rename (hR : SubstClosed pe R) {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {a b : ThesisTm Empty Φ n} {A : τ} (h : RepairedLe pe R β a b A)
    (ρ : Thesis.LambdaIter.LocallyNameless.TypedRenaming (toThesisCtx β) (toThesisCtx δ)) :
    RepairedLe pe R δ
      (Thesis.LambdaIter.LocallyNameless.Tm.rename ρ.toFun a)
      (Thesis.LambdaIter.LocallyNameless.Tm.rename ρ.toFun b) A := by
  have sub : PureTypedSubst pe (Ctx.nil : Ctx Empty τ) β δ
      (fun i => (Tm.bv (ρ.toFun i) : Tm Empty Φ m)) :=
    ⟨fun i => by
      have slot : δ.get (ρ.toFun i) = β.get i := by
        simpa only [Bridge.BoundCtx.get_toThesis] using ρ.typed i
      rw [← slot]
      exact .bv, fun _ => .bv⟩
  have translate (t : ThesisTm Empty Φ n) :
      Bridge.ofThesis (Thesis.LambdaIter.LocallyNameless.Tm.rename ρ.toFun t) =
        Tm.rename ρ.toFun (Bridge.ofThesis t) := by
    have h := Bridge.toThesis_rename ρ.toFun (Bridge.ofThesis t)
    simpa only [Bridge.toThesis_ofThesis, Bridge.ofThesis_toThesis] using
      (congrArg Bridge.ofThesis h).symm
  simpa only [RepairedLe, translate, Tm.bsubst_bv_eq_rename] using le_bsubst pe hR h sub

theorem le_underBinder (hR : SubstClosed pe R) {A B X : τ} {a b : ThesisTm Empty Φ 1}
    (h : RepairedLe pe R (.snoc .nil A) a b B) :
    RepairedLe pe R (.snoc (.snoc .nil X) A)
      (Thesis.LambdaIter.LocallyNameless.Tm.underBinder a)
      (Thesis.LambdaIter.LocallyNameless.Tm.underBinder b) B :=
  le_rename pe hR (δ := .snoc (.snoc .nil X) A) h
    (Thesis.LambdaIter.LocallyNameless.TypedRenaming.underBinder .nil X A)

theorem syn_comp_le (hR : SubstClosed pe R) {X Y Z : SynCat modelSig}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : classLe pe R (classOf (X, Y) f) (classOf (X, Y) f'))
    (hg : classLe pe R (classOf (Y, Z) g) (classOf (Y, Z) g')) :
    classLe pe R (classOf (X, Z) (f ≫ g)) (classOf (X, Z) (f' ≫ g')) := by
  induction f using ind with
  | H a ha =>
    induction f' using ind with
    | H a' ha' =>
      induction g using ind with
      | H b hb =>
        induction g' using ind with
        | H b' hb' =>
          have left : RepairedLe pe R (.snoc .nil X.ty) a a' Y.ty := hf
          have right : RepairedLe pe R (.snoc .nil Y.ty) b b' Z.ty := hg
          exact (Refinement.let₁ left (le_underBinder pe hR right) :
            RepairedLe pe R (.snoc .nil X.ty) (.let₁ a b.underBinder) (.let₁ a' b'.underBinder) Z.ty)

theorem comp_mono (hR : SubstClosed pe R) {X Y Z : RepairedSynCat (τ := τ) (Φ := Φ) pe}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : (repairedOrder pe R X Y).le f f') (hg : (repairedOrder pe R Y Z).le g g') :
    (repairedOrder pe R X Z).le (f ≫ g) (f' ≫ g') := by
  obtain ⟨f, rfl⟩ := (P).map_surjective f
  obtain ⟨f', rfl⟩ := (P).map_surjective f'
  obtain ⟨g, rfl⟩ := (P).map_surjective g
  obtain ⟨g', rfl⟩ := (P).map_surjective g'
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact syn_comp_le pe hR hf hg

theorem syn_le_refl {X Y : SynCat modelSig} (f : X ⟶ Y) :
    classLe pe R (classOf (X, Y) f) (classOf (X, Y) f) :=
  (repairedOrder pe R ((P).obj X) ((P).obj Y)).le_refl ((P).map f)

theorem syn_tensorLeft_le (hR : SubstClosed pe R) (Z : SynCat modelSig) {X Y : SynCat modelSig}
    {f f' : X ⟶ Y} (hf : classLe pe R (classOf (X, Y) f) (classOf (X, Y) f')) :
    classLe pe R (classOf (productObj Z X, productObj Z Y) (tensorLeft Z f))
      (classOf (productObj Z X, productObj Z Y) (tensorLeft Z f')) := by
  induction f using ind with
  | H a ha =>
    induction f' using ind with
    | H a' ha' =>
      have related : RepairedLe pe R (.snoc .nil X.ty) a a' Y.ty := hf
      have shifted : RepairedLe pe R (.snoc (.snoc (.snoc .nil (product Z.ty X.ty)) Z.ty) X.ty)
          (onNewest a) (onNewest a') Y.ty :=
        le_rename pe hR related ⟨fun _ => 0, Fin.cases rfl (fun i => i.elim0)⟩
      exact (Refinement.let₂ (Refinement.refl .bv)
          (Refinement.let₁ shifted (Refinement.refl (.pair .bv .bv))) :
        RepairedLe pe R (.snoc .nil (product Z.ty X.ty)) (tensorLeftTm a) (tensorLeftTm a')
          (product Z.ty Y.ty))

theorem whiskerLeft_mono (hR : SubstClosed pe R) (Z : RepairedSynCat (τ := τ) (Φ := Φ) pe)
    {X Y : RepairedSynCat (τ := τ) (Φ := Φ) pe} {f g : X ⟶ Y}
    (h : (repairedOrder pe R X Y).le f g) :
    (repairedOrder pe R (Z ⊗ X) (Z ⊗ Y)).le (Z ◁ f) (Z ◁ g) := by
  obtain ⟨f, rfl⟩ := (P).map_surjective f
  obtain ⟨g, rfl⟩ := (P).map_surjective g
  change (repairedOrder pe R _ _).le ((P).obj Z.as ◁ (P).map f) ((P).obj Z.as ◁ (P).map g)
  rw [repairedWhiskerLeft_map, repairedWhiskerLeft_map]
  exact syn_tensorLeft_le pe hR Z.as h

theorem syn_syntaxDesc_le (hR : SubstClosed pe R) {X Y Z : SynCat modelSig}
    {l l' : X ⟶ Z} {r r' : Y ⟶ Z}
    (hl : classLe pe R (classOf (X, Z) l) (classOf (X, Z) l'))
    (hr : classLe pe R (classOf (Y, Z) r) (classOf (Y, Z) r')) :
    classLe pe R (classOf (cop X Y, Z) (desc l r)) (classOf (cop X Y, Z) (desc l' r')) := by
  induction l using ind with
  | H a ha =>
    induction l' using ind with
    | H a' ha' =>
      induction r using ind with
      | H b hb =>
        induction r' using ind with
        | H b' hb' =>
          have left : RepairedLe pe R (.snoc .nil X.ty) a a' Z.ty := hl
          have right : RepairedLe pe R (.snoc .nil Y.ty) b b' Z.ty := hr
          exact (Refinement.case (Refinement.refl .bv) (le_underBinder pe hR left)
              (le_underBinder pe hR right) :
            RepairedLe pe R (.snoc .nil (cop X Y).ty)
              (.case (.bv 0) a.underBinder b.underBinder)
              (.case (.bv 0) a'.underBinder b'.underBinder) Z.ty)

theorem syn_desc_le (hR : SubstClosed pe R) {X Y Z : SynCat modelSig}
    {l l' : X ⟶ Z} {r r' : Y ⟶ Z}
    (hl : classLe pe R (classOf (X, Z) l) (classOf (X, Z) l'))
    (hr : classLe pe R (classOf (Y, Z) r) (classOf (Y, Z) r')) :
    classLe pe R (classOf (X ⨿ Y, Z) (coprod.desc l r)) (classOf (X ⨿ Y, Z) (coprod.desc l' r')) := by
  simp only [← copIso_inv_desc]
  exact syn_comp_le pe hR (syn_le_refl pe _) (syn_syntaxDesc_le pe hR hl hr)

theorem desc_map {X Y Z : SynCat modelSig} (l : X ⟶ Z) (r : Y ⟶ Z) :
    coprod.desc ((P).map l) ((P).map r) =
      (repairedProjectionCoprodIso pe X Y).inv ≫ (P).map (coprod.desc l r) := by
  have inl : (coprod.inl : (P).obj X ⟶ (P).obj X ⨿ (P).obj Y) ≫ (repairedProjectionCoprodIso pe X Y).inv =
      (P).map coprod.inl := by
    rw [← repairedProjection_coprodIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have inr : (coprod.inr : (P).obj Y ⟶ (P).obj X ⨿ (P).obj Y) ≫ (repairedProjectionCoprodIso pe X Y).inv =
      (P).map coprod.inr := by
    rw [← repairedProjection_coprodIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply coprod.hom_ext
  · rw [coprod.inl_desc, ← Category.assoc, inl, ← Functor.map_comp, coprod.inl_desc]
  · rw [coprod.inr_desc, ← Category.assoc, inr, ← Functor.map_comp, coprod.inr_desc]

theorem desc_mono (hR : SubstClosed pe R) {X Y Z : RepairedSynCat (τ := τ) (Φ := Φ) pe}
    {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (hf : (repairedOrder pe R X Z).le f f') (hg : (repairedOrder pe R Y Z).le g g') :
    (repairedOrder pe R (X ⨿ Y) Z).le (coprod.desc f g) (coprod.desc f' g') := by
  obtain ⟨f, rfl⟩ := (P).map_surjective f
  obtain ⟨f', rfl⟩ := (P).map_surjective f'
  obtain ⟨g, rfl⟩ := (P).map_surjective g
  obtain ⟨g', rfl⟩ := (P).map_surjective g'
  change (repairedOrder pe R _ _).le (coprod.desc ((P).map f) ((P).map g))
    (coprod.desc ((P).map f') ((P).map g'))
  rw [desc_map, desc_map]
  exact comp_mono pe hR ((repairedOrder pe R _ _).le_refl _) (syn_desc_le pe hR hf hg)

theorem syn_syntaxIterate_le (hR : SubstClosed pe R) {X Y : SynCat modelSig}
    {f f' : X ⟶ cop Y X}
    (hf : classLe pe R (classOf (X, cop Y X) f) (classOf (X, cop Y X) f')) :
    classLe pe R (classOf (X, Y) (Silmaril.Thesis.LambdaIter.Syn.SynCat.iterate (A := X) (B := Y) f))
      (classOf (X, Y) (Silmaril.Thesis.LambdaIter.Syn.SynCat.iterate (A := X) (B := Y) f')) := by
  induction f using ind with
  | H a ha =>
    induction f' using ind with
    | H a' ha' =>
      have related : RepairedLe pe R (.snoc .nil X.ty) a a' (cop Y X).ty := hf
      exact (Refinement.iter (Refinement.refl .bv) (le_underBinder pe hR related) :
        RepairedLe pe R (.snoc .nil X.ty)
          (.iter (.bv 0) a.underBinder) (.iter (.bv 0) a'.underBinder) Y.ty)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem syn_iterate_le (hR : SubstClosed pe R) {X Y : SynCat modelSig}
    {f f' : X ⟶ Y ⨿ X}
    (hf : classLe pe R (classOf (X, Y ⨿ X) f) (classOf (X, Y ⨿ X) f')) :
    classLe pe R (classOf (X, Y) (CategoryTheory.iterate (X := X) (Y := Y) f))
      (classOf (X, Y) (CategoryTheory.iterate (X := X) (Y := Y) f')) := by
  change classLe pe R (classOf (X, Y) (iterate' (A := X) (B := Y) f))
    (classOf (X, Y) (iterate' (A := X) (B := Y) f'))
  unfold iterate'
  exact syn_syntaxIterate_le pe hR (Y := Y) (syn_comp_le pe hR hf (syn_le_refl pe _))

theorem iterate_mono (hR : SubstClosed pe R) {X Y : RepairedSynCat (τ := τ) (Φ := Φ) pe}
    {f g : X ⟶ Y ⨿ X} (h : (repairedOrder pe R X (Y ⨿ X)).le f g) :
    (repairedOrder pe R X Y).le (CategoryTheory.iterate f) (CategoryTheory.iterate g) := by
  obtain ⟨f₀, rfl⟩ := repairedIteration_body_surjective pe f
  obtain ⟨g₀, rfl⟩ := repairedIteration_body_surjective pe g
  have h₀ : (repairedOrder pe R _ _).le ((P).map f₀) ((P).map g₀) := by
    have := comp_mono pe hR h ((repairedOrder pe R _ _).le_refl
      (repairedProjectionCoprodIso pe Y.as X.as).inv)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
  rw [repairedIteration_map, repairedIteration_map]
  exact syn_iterate_le pe hR h₀

/-- The refinement order satisfies the ordered strong Elgot Freyd laws. -/
theorem laws (hR : SubstClosed pe R) :
    letI := repairedOrder pe R
    LetIter.Semantics.Categorical.Ordered.Laws (RepairedSynCat (τ := τ) (Φ := Φ) pe) := by
  let _ := repairedOrder pe R
  exact
    { comp_mono := comp_mono pe hR
      whiskerLeft_mono := whiskerLeft_mono pe hR
      desc_mono := desc_mono pe hR
      iterate_mono := iterate_mono pe hR }

/-! ## Reflection back to derivations -/

local notation "ThesisHasType" => Thesis.LambdaIter.LocallyNameless.HasType
local notation "βᵀ" => Bridge.BoundCtx.toThesis

private theorem nativeTyping {n : Nat} {β : BoundCtx τ n} {t : ThesisTm Empty Φ n} {A : τ}
    (h : ThesisHasType Φ .nil (βᵀ β) t A) :
    LetIter.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty τ) β (Bridge.ofThesis t) A := by
  apply (Bridge.hasType_iff (Bridge.TypeCompat.canonical τ)
    (Bridge.InstrCompat.canonical Φ τ)).mpr
  simpa only [Bridge.Ctx.toThesis, Bridge.toThesis_ofThesis] using Nonempty.intro h

private theorem ofThesis_bsubst {n m : Nat} (σ : Fin n → ThesisTm Empty Φ m)
    (t : ThesisTm Empty Φ n) :
    Bridge.ofThesis (Thesis.LambdaIter.LocallyNameless.Tm.bsubst σ t) =
      Tm.bsubst (fun i => Bridge.ofThesis (σ i)) (Bridge.ofThesis t) := by
  have h := Bridge.toThesis_bsubst (fun i => Bridge.ofThesis (σ i)) (Bridge.ofThesis t)
  simpa only [Bridge.toThesis_ofThesis, Bridge.ofThesis_toThesis] using
    (congrArg Bridge.ofThesis h).symm

theorem le_thesis_bsubst (hR : SubstClosed pe R) {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {a b : ThesisTm Empty Φ n} {A : τ} {σ : Fin n → ThesisTm Empty Φ m}
    (h : RepairedLe pe R β a b A)
    (s : Thesis.LambdaIter.LocallyNameless.PureTypedSubst (Γ := .nil) (pureEff := pe) (βᵀ β) (βᵀ δ) σ) :
    RepairedLe pe R δ (Thesis.LambdaIter.LocallyNameless.Tm.bsubst σ a)
      (Thesis.LambdaIter.LocallyNameless.Tm.bsubst σ b) A := by
  let native : PureTypedSubst pe (Ctx.nil : Ctx Empty τ) β δ
      (fun i => Bridge.ofThesis (σ i)) := {
    typed := fun i => by
      rw [← Bridge.BoundCtx.get_toThesis β i]
      exact nativeTyping (s.typed i)
    pure := fun i => (Bridge.pure_iff (Bridge.EffCompat.canonical Φ ε) pe).mpr
      (by simpa only [Bridge.toThesis_ofThesis] using s.pure i)
  }
  simpa only [RepairedLe, ofThesis_bsubst] using le_bsubst pe hR h native

theorem le_packedTerm (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : ThesisTm Empty Φ n} {A : τ} (h : RepairedLe pe R β a b A) :
    RepairedLe pe R (.snoc .nil (packType (S := modelSig) (βᵀ β)))
      (packedTerm (S := modelSig) (βᵀ β) a) (packedTerm (S := modelSig) (βᵀ β) b) A :=
  le_thesis_bsubst pe hR h
    ⟨projectTyping (S := modelSig) (βᵀ β) Thesis.LambdaIter.LocallyNameless.HasType.newest,
      fun i => packedTerm_pure (S := modelSig) (βᵀ β) (t := .bv i) .bv⟩

theorem le_unpackedTerm (hR : SubstClosed pe R) {n : Nat} (β : BoundCtx τ n)
    {a b : ThesisTm Empty Φ 1} {A : τ}
    (h : RepairedLe pe R (.snoc .nil (packType (S := modelSig) (βᵀ β))) a b A) :
    RepairedLe pe R β (unpackedTerm (S := modelSig) (βᵀ β) a)
      (unpackedTerm (S := modelSig) (βᵀ β) b) A :=
  le_thesis_bsubst pe hR h
    ⟨fun i => Fin.cases (packTermTyping (S := modelSig) (βᵀ β)) (fun j => j.elim0) i,
      fun _ => packTerm_pure (S := modelSig) (βᵀ β)⟩

theorem packedArrow_le_iff (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : ThesisTm Empty Φ n} {A : τ}
    (ha : ThesisHasType Φ .nil (βᵀ β) a A) (hb : ThesisHasType Φ .nil (βᵀ β) b A) :
    classLe pe R (repairedHomClass pe (packedArrow (S := modelSig) ha))
        (repairedHomClass pe (packedArrow (S := modelSig) hb)) ↔ RepairedLe pe R β a b A := by
  constructor
  · intro h
    have packed : RepairedLe pe R (.snoc .nil (packType (S := modelSig) (βᵀ β)))
        (packedTerm (S := modelSig) (βᵀ β) a) (packedTerm (S := modelSig) (βᵀ β) b) A := h
    have lhs := RepairedEqv.of_eqv pe (β := β) (unpacked_packed (S := modelSig) ha)
    have rhs := RepairedEqv.of_eqv pe (β := β) (unpacked_packed (S := modelSig) hb)
    exact (RepairedEqv.toLe (AbortEquiv.symm lhs)).trans
      ((le_unpackedTerm pe hR β packed).trans (RepairedEqv.toLe rhs))
  · intro h
    exact le_packedTerm pe hR h

/-- Precomposition with an isomorphism reflects and preserves the order. -/
theorem iso_comp_le_iff (hR : SubstClosed pe R) {X X' Y : RepairedSynCat (τ := τ) (Φ := Φ) pe}
    (i : X' ≅ X) (f g : X ⟶ Y) :
    (repairedOrder pe R X' Y).le (i.hom ≫ f) (i.hom ≫ g) ↔ (repairedOrder pe R X Y).le f g := by
  constructor
  · intro h
    have := comp_mono pe hR ((repairedOrder pe R _ _).le_refl i.inv) h
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using this
  · intro h
    exact comp_mono pe hR ((repairedOrder pe R _ _).le_refl i.hom) h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Reflection**: the syntactic order on denotations is repaired refinement. -/
theorem denoteInSyntax_le_iff (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ}
    (da : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β a A)
    (db : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β b A) :
    (repairedOrder pe R _ _).le (repairedDenoteInSyntax pe da) (repairedDenoteInSyntax pe db) ↔
      Refinement pe Γ₀ (repairedTheory R) β a b A := by
  let _ := repairedInstructionModel (τ := τ) (Φ := Φ) pe
  have pa := repairedPacked_map pe (repairedTensorComparison_map pe) (fun _ => rfl) da
  have pb := repairedPacked_map pe (repairedTensorComparison_map pe) (fun _ => rfl) db
  obtain ⟨ha⟩ := (Bridge.hasType_iff (Bridge.TypeCompat.canonical τ)
    (Bridge.InstrCompat.canonical Φ τ)).mp da.toHasType
  obtain ⟨hb⟩ := (Bridge.hasType_iff (Bridge.TypeCompat.canonical τ)
    (Bridge.InstrCompat.canonical Φ τ)).mp db.toHasType
  rw [← iso_comp_le_iff pe hR ((repairedValues pe).mapIso (packedEnvIso (Φ := Φ) pe β).symm)]
  change (repairedOrder pe R _ _).le
    ((repairedValues pe).map (packedEnvIso (Φ := Φ) pe β).inv ≫ denote _ _ da)
    ((repairedValues pe).map (packedEnvIso (Φ := Φ) pe β).inv ≫ denote _ _ db) ↔ _
  rw [← pa, ← pb]
  change classLe pe R (repairedHomClass pe (packedNative pe da))
    (repairedHomClass pe (packedNative pe db)) ↔ _
  rw [packedNative_repaired_reification pe da ha, packedNative_repaired_reification pe db hb,
    packedArrow_le_iff pe hR ha hb]
  simp only [RepairedLe, Bridge.ofThesis_toThesis]

/-- Primitive refinements hold in the syntactic ordered model. -/
theorem primitive_sound (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : R β a b A)
    (da : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β a A)
    (db : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β b A) :
    (repairedOrder pe R _ _).le (repairedDenoteInSyntax pe da) (repairedDenoteInSyntax pe db) :=
  (denoteInSyntax_le_iff pe hR da db).2 (.primitive (Or.inl h) da.toHasType db.toHasType)

/-- **Soundness and completeness** of repaired refinement for substitution-closed
primitive theories. -/
theorem refinement_iff_orderedValidity (hR : SubstClosed pe R) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ}
    (da : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β a A)
    (db : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β b A) :
    Refinement pe Γ₀ (repairedTheory R) β a b A ↔ RepairedOrderedValidity pe R da db := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord L coh shared pure hRm
    let _ := ord
    exact LetIter.Semantics.Categorical.Ordered.denote_le_of_refinement_shared J L M coh shared pure
      (fun hxy dx dy => hxy.elim (fun r => hRm r dx dy) fun s => le_of_eq
        (LetIter.Semantics.Categorical.denote_abortEquiv_of_coherent_shared_tensor J M coh shared pure
          (.primitive s dx.toHasType dy.toHasType) dx dy)) h da db
  · intro h
    let _ := repairedInstructionModel (τ := τ) (Φ := Φ) pe
    have hle := h (repairedValues (τ := τ) (Φ := Φ) pe) (typeModel (τ := τ) (Φ := Φ) pe)
      (repairedOrder pe R) (laws pe hR) (repairedTypingCoherent_empty pe)
      (repairedValues_sharedTensor pe) (repairedInstructionModel_pure pe)
      (fun r dx dy => primitive_sound pe hR r dx dy)
    exact (denoteInSyntax_le_iff pe hR da db).1 hle

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic.OrderedProofs
