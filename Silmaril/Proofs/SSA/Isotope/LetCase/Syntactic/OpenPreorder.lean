module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Soundness.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Equations.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPacking
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenTheory

/-! # Proofs: preorder Elgot conservativity over name-resolved free contexts

In a strong Elgot model, the embedded LetIter denotation is the direct LetCase
one, and the LetIter order laws give the LetCase ones. The packing comparison of
`OpenPacking` therefore applies inside the ordered strong Elgot class:
- `coherent_open`: typing coherence for closed syntax gives typing coherence
  at any free context, since the packing comparison is an isomorphism;
- `open_axioms_of_closed`: a model of the closed preorder axioms satisfies the
  direct open axioms, by cancelling the variable read;
- `pack_le`: an open inequality packs to the closed inequality.
Then #8164's closed conservativity and #8114's unpacking give the open
refinement.
-/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreorderProofs

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm TypedRelation DerivSubst AbortSequence)
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj ctxObj boundObj boundVar
  freeLookup)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)
open Ordered.Preorder (PSig preTheory)
open OpenPackingProofs (ctxIso boundIso packMap freeVar_denote boundVar_denote)
open scoped LetSeq.StraightLine.Structural

variable {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α} [∀ k, Preorder (P k)]
  {ν : Type} [DecidableEq ν]

local notation "Σ'" => PSig K P src trg
local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

section Semantic

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel (Ty α) V) {Φ : Type} [HasTy Φ (Ty α)] [InstructionModel J M Φ]

/-- Closed LetIter coherence gives closed LetCase coherence. -/
theorem coherent_closed
    (coh₀ : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ) :
    TypingCoherent J M Empty Φ := fun d d' => by
  rw [← Semantics.Categorical.Embedded.denote_derivation J M d,
    ← Semantics.Categorical.Embedded.denote_derivation J M d']
  exact coh₀ _ _

/-- A section of the packed environment map. -/
noncomputable def packSection (Γ : Ctx ν (Ty α)) {n : Nat} (β : BoundCtx (Ty α) n) :
    envObj M Γ β ⟶ envObj M Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) :=
  ((ctxIso M Γ).inv ⊗ₘ (boundIso M β).inv) ≫ (M.productIso _ _).inv ≫
    lift (toUnit _) (lift (toUnit _) (𝟙 _))

omit [DecidableEq ν] [SymmetricCategory V] [DistributiveTensor V] [HasTy Φ (Ty α)] in
theorem packSection_packMap (Γ : Ctx ν (Ty α)) {n : Nat} (β : BoundCtx (Ty α) n) :
    packSection M Γ β ≫ packMap M Γ β = 𝟙 _ := by
  simp only [packSection, packMap, boundVar, LetIter.Semantics.Categorical.boundLookup,
    Category.assoc]
  simp [MonoidalCategory.tensorHom_comp_tensorHom]
  rfl

/-- The packed derivations of an open derivation. -/
theorem pack_comparison (coh₀ : TypingCoherent J M Empty Φ) {Γ : Ctx ν (Ty α)} {n : Nat}
    {β : BoundCtx (Ty α) n} {t : Tm ν Φ n} {A : Ty α} (d : Derivation Φ Γ β t A) :
    ∃ dp : Derivation Φ Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) (pack Γ t) A,
      denote J M dp = J.map (packMap M Γ β) ≫ denote J M d := by
  let dρ : ∀ {x : ν} {B : Ty α}, Γ.lookup x = some B →
      Derivation Φ Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) (freeVarTm Γ x) B :=
    fun hx => Classical.choice (Derivation.ofHasType
      (.let₁ fstTm_hasType (HasType.underBinder (OpenReflectionProofs.ctxPathTm_hasType' hx))))
  let dσ : DerivSubst (Γ := Γ₀) β (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β)))
      (boundVarTm (Φ := Φ)) :=
    fun i => Classical.choice (Derivation.ofHasType
      (.let₁ sndTm_hasType (HasType.underBinder (NativeReflectionProofs.boundLookupTm_hasType' β i))))
  exact ⟨d.substAll dρ dσ, Semantics.Categorical.denote_substAll_along J M d dρ dσ _
    (fun hx => freeVar_denote J M coh₀ β hx _) (fun i => boundVar_denote J M coh₀ Γ β i _)⟩

/-- **Closed coherence gives coherence at every free context**: the packing
comparison is a split epimorphism. -/
theorem coherent_open (coh₀ : TypingCoherent J M Empty Φ) : TypingCoherent J M ν Φ := by
  intro Γ n β t A d d'
  obtain ⟨dp, hp⟩ := pack_comparison J M coh₀ d
  obtain ⟨dp', hp'⟩ := pack_comparison J M coh₀ d'
  have e : J.map (packMap M Γ β) ≫ denote J M d = J.map (packMap M Γ β) ≫ denote J M d' :=
    hp.symm.trans ((coh₀ dp dp').trans hp')
  have e' := congrArg (fun f => J.map (packSection M Γ β) ≫ f) e
  simp only [← Category.assoc, ← J.map_comp, packSection_packMap, J.map_id, Category.id_comp] at e'
  exact e'

variable [∀ X Y : C, Preorder (X ⟶ Y)]

omit [SymmetricCategory V] [DistributiveTensor V] [HasTy Φ (Ty α)] in
/-- Reading the only variable of a one-slot context is a split epimorphism. -/
theorem bv0_section (X : Ty α) :
    lift (toUnit (M.obj X)) (lift (toUnit (M.obj X)) (𝟙 (M.obj X))) ≫
      boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc X) 0 = 𝟙 _ :=
  (lift_snd_assoc _ _ _).trans (lift_snd _ _)

/-- **An open inequality packs to the closed one.** -/
theorem pack_le (L : LetIter.Semantics.Categorical.Ordered.Laws C)
    (coh₀ : TypingCoherent J M Empty Φ) {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Φ n} {A : Ty α} (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A)
    (hle : denote J M da ≤ denote J M db)
    (dpa : Derivation Φ Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) (pack Γ a) A)
    (dpb : Derivation Φ Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) (pack Γ b) A) :
    denote J M dpa ≤ denote J M dpb := by
  obtain ⟨da', ea⟩ := pack_comparison J M coh₀ da
  obtain ⟨db', eb⟩ := pack_comparison J M coh₀ db
  rw [coh₀ dpa da', coh₀ dpb db', ea, eb]
  exact L.comp_mono le_rfl hle

end Semantic

section SemanticPre

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel (Ty α) V) [InstructionModel J M (PSig K P src trg)]
  [∀ X Y : C, Preorder (X ⟶ Y)]

/-- **A model of the closed preorder axioms satisfies the direct open axioms.** -/
theorem open_axioms_of_closed (L : LetIter.Semantics.Categorical.Ordered.Laws C)
    (coh₀ : TypingCoherent J M Empty Σ')
    (hR₀ : ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m}
      {B : Ty α}, Ordered.embedTheory (preTheory (K := K) (P := P) (src := src) (trg := trg)) γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B),
        LetIter.Semantics.Categorical.denote J M dx ≤ LetIter.Semantics.Categorical.denote J M dy)
    {Γ : Ctx ν (Ty α)} {m : Nat} {γ : BoundCtx (Ty α) m} {x y : Tm ν Σ' m} {B : Ty α}
    (h : openPreTheory (K := K) (P := P) (src := src) (trg := trg) γ x y B)
    (dx : Derivation Σ' Γ γ x B) (dy : Derivation Σ' Γ γ y B) :
    denote J M dx ≤ denote J M dy := by
  obtain ⟨k, p, q, t, hpq, rfl, rfl⟩ := h
  have hx := dx.toHasType
  cases hx with
  | op ht =>
    obtain ⟨dt⟩ := Derivation.ofHasType ht
    have cohν : TypingCoherent J M ν Σ' := coherent_open J M coh₀
    rw [cohν dx (.op dt), cohν dy (.op (f := (⟨k, q⟩ : Σ')) dt)]
    have h₀ := hR₀ ⟨.op ⟨k, p⟩ (.bv 0), .op ⟨k, q⟩ (.bv 0), ⟨k, p, q, .bv 0, hpq, rfl, rfl⟩, rfl, rfl⟩
      (Morphism.CaseIter.derivation (Derivation.op (Φ := Σ') (Γ := Γ₀)
        (β := BoundCtx.nil.snoc (src k)) (f := ⟨k, p⟩) (.bv (ι := 0))))
      (Morphism.CaseIter.derivation (Derivation.op (Φ := Σ') (Γ := Γ₀)
        (β := BoundCtx.nil.snoc (src k)) (f := ⟨k, q⟩) (.bv (ι := 0))))
    rw [Semantics.Categorical.Embedded.denote_derivation,
      Semantics.Categorical.Embedded.denote_derivation] at h₀
    change J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (src k)) 0) ≫
        InstructionModel.denote (J := J) (M := M) (⟨k, p⟩ : Σ') ≤
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (src k)) 0) ≫
        InstructionModel.denote (J := J) (M := M) (⟨k, q⟩ : Σ') at h₀
    have hI : InstructionModel.denote (J := J) (M := M) (⟨k, p⟩ : Σ') ≤
        InstructionModel.denote (J := J) (M := M) (⟨k, q⟩ : Σ') := by
      have := L.comp_mono (le_refl (J.map (lift (toUnit (M.obj (src k)))
        (lift (toUnit (M.obj (src k))) (𝟙 (M.obj (src k))))))) h₀
      simpa only [← Category.assoc, ← J.map_comp, bv0_section, J.map_id, Category.id_comp] using this
    exact L.comp_mono le_rfl hI

end SemanticPre

/-! ## Soundness and completeness -/

local notation "Q₀" => preTheory (K := K) (P := P) (src := src) (trg := trg)
local notation "Qo" => openPreTheory (K := K) (P := P) (src := src) (trg := trg) (ν := ν)

/-- **Soundness**: open refinement over the direct open axioms holds in every
open ordered strong Elgot model. -/
theorem openValid_of_refinement {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    OpenElgotValid false Γ Qo da db := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord L coh₀ shared pure hOpen
  let _ := ord
  have cohC : TypingCoherent J M ν Σ' := coherent_open J M (coherent_closed J M coh₀)
  rw [Semantics.Categorical.Embedded.denote_derivation,
    Semantics.Categorical.Embedded.denote_derivation]
  exact Semantics.Categorical.denote_le_of_refinement J M
    (Semantics.Categorical.Embedded.freydLaws_of_laws L) cohC shared pure
    (fun hr dx dy => by
      have := hOpen hr dx dy
      rwa [Semantics.Categorical.Embedded.denote_derivation,
        Semantics.Categorical.Embedded.denote_derivation] at this) h da db

/-- The typed pure interpretation of the closed preorder axioms is contained in the
direct open axioms. -/
theorem direct_of_pullback {Γ : Ctx ν (Ty α)} {m : Nat} {γ : BoundCtx (Ty α) m}
    {x y : Tm ν Σ' m} {B : Ty α} (h : openTheory false Q₀ Γ γ x y B) :
    Qo γ x y B ∨ AbortSequence Γ γ x y B := by
  rcases h with h | h
  · cases h with
    | interp h₀ _ _ _ _ =>
      obtain ⟨k, p, q, t, hpq, rfl, rfl⟩ := h₀
      exact Or.inl ⟨k, p, q, _, hpq, rfl, rfl⟩
  · exact Or.inr h

/-- **Completeness**: open ordered strong Elgot validity over a name-resolved free
context reflects into open refinement over the direct axioms. -/
theorem refinement_of_openValid {Γ : Ctx ν (Ty α)} (hΓ : NameResolved Γ) {n : Nat}
    {β : BoundCtx (Ty α) n} {a b : Tm ν Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A)
    (hv : OpenElgotValid false Γ Qo da db) :
    Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A := by
  have hpa := pack_hasType (Φ := Σ') false da.toHasType
  have hpb := pack_hasType (Φ := Σ') false db.toHasType
  rw [envObj_ty] at hpa hpb
  obtain ⟨dpa⟩ := Derivation.ofHasType hpa
  obtain ⟨dpb⟩ := Derivation.ofHasType hpb
  have hcv : LetIter.Semantics.Categorical.Ordered.OrderedLocallySmallValidity false
      (Ordered.embedTheory Q₀) (Morphism.CaseIter.derivation dpa)
      (Morphism.CaseIter.derivation dpb) := by
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord L coh₀ shared pure hR₀
    let _ := ord
    have cohC₀ : TypingCoherent J M Empty Σ' := coherent_closed J M coh₀
    have hle := hv J M ord L coh₀ shared pure (fun hr dx dy => by
      rw [Semantics.Categorical.Embedded.denote_derivation,
        Semantics.Categorical.Embedded.denote_derivation]
      exact open_axioms_of_closed J M L cohC₀ hR₀ hr dx dy)
    rw [Semantics.Categorical.Embedded.denote_derivation,
      Semantics.Categorical.Embedded.denote_derivation] at hle
    rw [Semantics.Categorical.Embedded.denote_derivation,
      Semantics.Categorical.Embedded.denote_derivation]
    exact pack_le J M L cohC₀ da db hle dpa dpb
  have hcr := (Structural.Finite.Stop.refinement_iff_valid_pre dpa dpb).2 hcv
  have hcr' : Refinement false Γ₀ (theory Q₀)
      (.snoc .nil (envObj (nativeTypeModel (τ := Ty α) (Φ := Σ') false) Γ β).obj.ty)
      (pack Γ a) (pack Γ b) A := by
    rw [envObj_ty]
    exact hcr
  exact (OpenTheoryProofs.refinement_of_pack false hΓ da.toHasType db.toHasType hcr').monotone
    direct_of_pullback

omit [∀ k, Preorder (P k)] in
/-- A primitive call sequences its argument: `op f t ≡ let x = t in op f x`. -/
theorem op_seq {Γ : Ctx ν (Ty α)} {m : Nat} {γ : BoundCtx (Ty α) m} {f : Σ'} {t : Tm ν Σ' m}
    (ht : HasType Σ' Γ γ t (instrSrc f)) :
    LocallyNameless.Equiv false Γ γ (.op f t) (.let₁ t (.op f (.bv 0))) (instrTrg f) := by
  have e1 : LocallyNameless.Equiv false Γ γ (.let₁ (.op f t) (.bv 0)) (.op f t) (instrTrg f) :=
    .ax (.structural (.letEta _)) (.let₁ (.op ht) .bv) (.op ht)
  have e2 : LocallyNameless.Equiv false Γ γ (.let₁ (.op f t) (.bv 0))
      (.let₁ t (.let₁ (.op f (.bv 0)) (.bv 0))) (instrTrg f) :=
    .ax (.sequencing (.bindOp _ _)) (.let₁ (.op ht) .bv) (.let₁ ht (.let₁ (.op .bv) .bv))
  have e3 : LocallyNameless.Equiv false Γ (γ.snoc (instrSrc f)) (.let₁ (.op f (.bv 0)) (.bv 0))
      (.op f (.bv 0)) (instrTrg f) :=
    .ax (.structural (.letEta _)) (.let₁ (.op .bv) .bv) (.op .bv)
  exact e1.symm.trans (e2.trans (.let₁ (.refl ht) e3))

/-- The direct open axioms are derivable from the typed pure interpretation of
the closed preorder axioms, through argument sequencing. -/
theorem pullback_of_direct {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement false Γ (fun γ x y B => Qo γ x y B ∨ AbortSequence Γ γ x y B) β a b A) :
    Refinement false Γ (openTheory false Q₀ Γ) β a b A := by
  refine Refinement.bind (fun {m γ' x y B} r ha hb => ?_) h
  rcases r with ⟨k, p, q, t, hpq, rfl, rfl⟩ | r
  · cases ha with
    | op ht =>
      have inst : openTheory false Q₀ Γ (γ'.snoc (src k)) (.op (⟨k, p⟩ : Σ') (.bv 0))
          (.op (⟨k, q⟩ : Σ') (.bv 0)) (trg k) :=
        Or.inl (OpenInstance.interp (β₀ := BoundCtx.nil.snoc (src k)) (σ := fun _ => .bv 0)
          (show Q₀ (BoundCtx.nil.snoc (src k)) (.op (⟨k, p⟩ : Σ') (.bv 0)) (.op (⟨k, q⟩ : Σ') (.bv 0))
            (trg k) from ⟨k, p, q, .bv 0, hpq, rfl, rfl⟩) (.op .bv) (.op .bv)
          (fun i => Fin.cases .bv (fun j => j.elim0) i) (fun _ => .bv))
      have step : Refinement false Γ (openTheory false Q₀ Γ) γ'
          (.let₁ t (.op (⟨k, p⟩ : Σ') (.bv 0))) (.let₁ t (.op (⟨k, q⟩ : Σ') (.bv 0))) (trg k) :=
        Refinement.let₁ (Refinement.refl ht) (.primitive inst (.op .bv) (.op .bv))
      exact (Refinement.equiv (op_seq ht)).trans
        (step.trans (Refinement.equiv (op_seq (f := (⟨k, q⟩ : Σ')) ht).symm))
  · exact .primitive (Or.inr r) ha hb

end Silmaril.Isotope.LetCase.Syntactic.OpenPreorderProofs
