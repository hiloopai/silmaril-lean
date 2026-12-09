module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenCompleteness.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheoryCompleteness.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Projection.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.EnvSubstitution.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Equations.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenCompleteness
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection

/-! # Proofs: the semantic packing comparison in every lawful model

In any distributive Freyd model, the packed environment `ctxProd Γ × boundProd β`
is identified with `envObj M Γ β` by the iterated product comparisons
(`ctxIso`, `boundIso`). Reading it as `p`, each projection path of the
canonical packing denotes `p` followed by the lookup it encodes:
- `ctxPath_denote` and `boundLookup_denote` follow the recursion of
  `ctxLookup` and `boundLookup`;
- `freeVar_denote` and `boundVar_denote` cover the whole environment.

So `pack Γ a` denotes `J.map p ≫ denote a` (`denote_substAll_along`). A model
of an open theory therefore satisfies its packed instances (`packed_valid`).
Conversely, over a name-resolved context, unpacking returns a model of the
packed instances to the open theory (`valid_of_packed`).
-/

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPackingProofs

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm TypedRelation DerivSubst)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel envObj ctxObj
  boundObj ctxLookup boundLookup boundVar freeLookup)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ] {ν : Type} [DecidableEq ν]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

section Semantic

variable {V C : Type*} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J] (M : TypeModel τ V) [InstructionModel J M Φ]

/-- The packed free context is the free context object. -/
@[expose] noncomputable def ctxIso : (Δ : Ctx ν τ) → M.obj (ctxProd Δ) ≅ ctxObj M Δ
  | .nil => M.unitIso
  | .snoc Δ _ A => M.productIso (ctxProd Δ) A ≪≫ MonoidalCategory.tensorIso (ctxIso Δ) (Iso.refl _)

/-- The packed bound context is the bound context object. -/
@[expose] noncomputable def boundIso : {n : Nat} → (β : BoundCtx τ n) → M.obj (boundProd β) ≅ boundObj M β
  | 0, .nil => M.unitIso
  | _ + 1, .snoc β A =>
      M.productIso (boundProd β) A ≪≫ MonoidalCategory.tensorIso (boundIso β) (Iso.refl _)

local notation "bv0" X => boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc X) 0

/-- The free projection path of a name denotes its lookup. -/
theorem ctxPath_denote (coh : TypingCoherent J M Empty Φ) :
    ∀ {Δ : Ctx ν τ} {x : ν} {B : τ} (h : Δ.lookup x = some B)
      (d : Derivation Φ Γ₀ (BoundCtx.nil.snoc (ctxProd Δ)) (ctxPathTm Δ x) B),
      denote J M d = J.map ((bv0 (ctxProd Δ)) ≫ (ctxIso M Δ).hom ≫ ctxLookup M x h)
  | .nil, _, _, h, _ => by simp [Ctx.lookup] at h
  | .snoc Δ none A, x, B, h, d => by
    obtain ⟨dP⟩ := Derivation.ofHasType (OpenReflectionProofs.ctxPathTm_hasType' (Φ := Φ) (Δ := Δ) h)
    rw [coh d (.let₁ (Derivation.let₂ (.bv (ι := 0)) (.bv (ι := 1))) (dP.underBinder (X := _))),
      Silmaril.Isotope.LetCase.Semantics.Categorical.denote_seq J M _ dP _ _
        (Silmaril.Isotope.LetCase.Semantics.Categorical.denote_fst J M)
        (ctxPath_denote coh (Δ := Δ) h dP)]
    congr 1
    simp only [ctxIso, ctxLookup, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
      Category.assoc, tensorHom_fst_assoc]
  | .snoc Δ (some y) A, x, B, h, d => by
    by_cases hxy : x = y
    · subst hxy
      have hA : A = B := by simpa [Ctx.lookup] using h
      subst hA
      revert d
      rw [show ctxPathTm (Φ := Φ) (Δ.snoc (some x) A) x = sndTm by simp [ctxPathTm]]
      intro d
      rw [coh d (Derivation.let₂ (.bv (ι := 0)) (.bv (ι := 0))),
        Silmaril.Isotope.LetCase.Semantics.Categorical.denote_snd J M]
      congr 1
      simp only [ctxIso, ctxLookup, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
        Category.assoc, dite_true, tensorHom_snd, Category.comp_id]
    · have h' : Δ.lookup x = some B := by simpa [Ctx.lookup, hxy] using h
      revert d
      rw [show ctxPathTm (Φ := Φ) (Δ.snoc (some y) A) x =
        .let₁ fstTm (Tm.underBinder (ctxPathTm Δ x)) by simp [ctxPathTm, hxy]]
      intro d
      obtain ⟨dP⟩ := Derivation.ofHasType (OpenReflectionProofs.ctxPathTm_hasType' (Φ := Φ) (Δ := Δ) h')
      rw [coh d (.let₁ (Derivation.let₂ (.bv (ι := 0)) (.bv (ι := 1))) (dP.underBinder (X := _))),
        Silmaril.Isotope.LetCase.Semantics.Categorical.denote_seq J M _ dP _ _
          (Silmaril.Isotope.LetCase.Semantics.Categorical.denote_fst J M)
          (ctxPath_denote coh (Δ := Δ) h' dP)]
      congr 1
      simp only [ctxIso, ctxLookup, hxy, dite_false, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
        Iso.refl_hom, Category.assoc, tensorHom_fst_assoc]

/-- The bound projection path of an index denotes its bound lookup. -/
theorem boundLookup_denote (coh : TypingCoherent J M Empty Φ) :
    ∀ {n : Nat} (β : BoundCtx τ n) (i : Fin n)
      (d : Derivation Φ Γ₀ (BoundCtx.nil.snoc (boundProd β)) (boundLookupTm i) (β.get i)),
      denote J M d = J.map ((bv0 (boundProd β)) ≫ (boundIso M β).hom ≫ boundLookup M i)
  | _ + 1, .snoc β A, i, d => by
    revert d
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d
      rw [coh d (Derivation.let₂ (Φ := Φ) (A := boundProd β) (B := A) (.bv (ι := 0)) (.bv (ι := 0))),
        Silmaril.Isotope.LetCase.Semantics.Categorical.denote_snd J M]
      congr 1
      simp only [boundIso, boundLookup, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
        Category.assoc, Fin.cases_zero]
      erw [tensorHom_snd, Category.comp_id]
    · intro d
      obtain ⟨dP⟩ := Derivation.ofHasType (NativeReflectionProofs.boundLookupTm_hasType' (Φ := Φ) β j)
      rw [coh d (.let₁ (Derivation.let₂ (.bv (ι := 0)) (.bv (ι := 1))) (dP.underBinder (X := _))),
        Silmaril.Isotope.LetCase.Semantics.Categorical.denote_seq J M _ dP _ _
          (Silmaril.Isotope.LetCase.Semantics.Categorical.denote_fst J M)
          (boundLookup_denote coh β j dP)]
      congr 1
      simp only [boundIso, boundLookup, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
        Category.assoc, Fin.cases_succ, tensorHom_fst_assoc]

/-- The packed environment, read as the environment object. -/
@[expose] noncomputable def packMap (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) :
    envObj M Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) ⟶ envObj M Γ β :=
  (bv0 (product (ctxProd Γ) (boundProd β))) ≫ (M.productIso _ _).hom ≫
    ((ctxIso M Γ).hom ⊗ₘ (boundIso M β).hom)

/-- **The free path of the packing denotes the packed read of the name.** -/
theorem freeVar_denote (coh : TypingCoherent J M Empty Φ) {Γ : Ctx ν τ} {n : Nat}
    (β : BoundCtx τ n) {x : ν} {B : τ} (h : Γ.lookup x = some B)
    (d : Derivation Φ Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) (freeVarTm Γ x) B) :
    denote J M d = J.map (packMap M Γ β ≫ freeLookup M (β := β) x h) := by
  obtain ⟨dP⟩ := Derivation.ofHasType (OpenReflectionProofs.ctxPathTm_hasType' (Φ := Φ) h)
  rw [coh d (.let₁ (Derivation.let₂ (.bv (ι := 0)) (.bv (ι := 1))) (dP.underBinder (X := _))),
    Silmaril.Isotope.LetCase.Semantics.Categorical.denote_seq J M _ dP _ _
      (Silmaril.Isotope.LetCase.Semantics.Categorical.denote_fst J M) (ctxPath_denote J M coh h dP)]
  congr 1
  simp only [packMap, freeLookup, Category.assoc, tensorHom_fst_assoc]

omit [DecidableEq ν] in
/-- **The bound path of the packing denotes the packed read of the index.** -/
theorem boundVar_denote (coh : TypingCoherent J M Empty Φ) (Γ : Ctx ν τ) {n : Nat}
    (β : BoundCtx τ n) (i : Fin n)
    (d : Derivation Φ Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) (boundVarTm i)
      (β.get i)) :
    denote J M d = J.map (packMap M Γ β ≫ boundVar M (Γ := Γ) i) := by
  obtain ⟨dP⟩ := Derivation.ofHasType (NativeReflectionProofs.boundLookupTm_hasType' (Φ := Φ) β i)
  rw [coh d (.let₁ (Derivation.let₂ (.bv (ι := 0)) (.bv (ι := 0))) (dP.underBinder (X := _))),
    Silmaril.Isotope.LetCase.Semantics.Categorical.denote_seq J M _ dP _ _
      (Silmaril.Isotope.LetCase.Semantics.Categorical.denote_snd J M) (boundLookup_denote J M coh β i dP)]
  congr 1
  simp only [packMap, boundVar, Category.assoc, tensorHom_snd_assoc]

variable [∀ X Y : C, Preorder (X ⟶ Y)]

/-- **A model of an open theory satisfies its packed instances.** -/
theorem packed_valid (L : Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered.FreydLaws C)
    (coh₀ : TypingCoherent J M Empty Φ) {Γ : Ctx ν τ} {R' : TypedRelation ν Φ τ}
    (hR' : ∀ {k : Nat} {γ : BoundCtx τ k} {x y : Tm ν Φ k} {B : τ}, R' γ x y B →
      ∀ (dx : Derivation Φ Γ γ x B) (dy : Derivation Φ Γ γ y B), denote J M dx ≤ denote J M dy)
    {k : Nat} {γ : BoundCtx τ k} {x y : Tm Empty Φ k} {B : τ} (h : PackedInstance Γ R' γ x y B) :
    ∀ (dx : Derivation Φ Γ₀ γ x B) (dy : Derivation Φ Γ₀ γ y B), denote J M dx ≤ denote J M dy := by
  cases h with
  | @pack n β a b A h ha hb =>
    intro dx dy
    obtain ⟨da⟩ := Derivation.ofHasType ha
    obtain ⟨db⟩ := Derivation.ofHasType hb
    let dρ : ∀ {x : ν} {B : τ}, Γ.lookup x = some B →
        Derivation Φ Γ₀ (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β))) (freeVarTm Γ x) B :=
      fun hx => Classical.choice (Derivation.ofHasType
        (.let₁ fstTm_hasType (HasType.underBinder (OpenReflectionProofs.ctxPathTm_hasType' hx))))
    let dσ : DerivSubst (Γ := Γ₀) β (BoundCtx.nil.snoc (product (ctxProd Γ) (boundProd β)))
        (boundVarTm (Φ := Φ)) :=
      fun i => Classical.choice (Derivation.ofHasType
        (.let₁ sndTm_hasType (HasType.underBinder (NativeReflectionProofs.boundLookupTm_hasType' β i))))
    have hρ : ∀ {x : ν} {B : τ} (hx : Γ.lookup x = some B),
        denote J M (dρ hx) = J.map (packMap M Γ β ≫ freeLookup M (β := β) x hx) :=
      fun hx => freeVar_denote J M coh₀ β hx _
    have hσ : ∀ i, denote J M (dσ i) = J.map (packMap M Γ β ≫ boundVar M (Γ := Γ) i) :=
      fun i => boundVar_denote J M coh₀ Γ β i _
    rw [coh₀ dx (da.substAll dρ dσ), coh₀ dy (db.substAll dρ dσ),
      Silmaril.Isotope.LetCase.Semantics.Categorical.denote_substAll_along J M da dρ dσ _ hρ hσ,
      Silmaril.Isotope.LetCase.Semantics.Categorical.denote_substAll_along J M db dρ dσ _ hρ hσ]
    exact L.comp_mono le_rfl (hR' h da db)

/-- **Over a name-resolved context, a model of the packed instances satisfies
the open theory**, by unpacking. -/
theorem valid_of_packed [FreydCategory.CentralUnit J] {ε : Type} [HasEff Φ ε] (pe : ε)
    (L : Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered.FreydLaws C)
    (cohν : TypingCoherent J M ν Φ)
    (shared : ∀ X Y : V, ∃ e : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {R' : TypedRelation ν Φ τ}
    (hP : ∀ {k : Nat} {γ : BoundCtx τ k} {x y : Tm Empty Φ k} {B : τ}, PackedInstance Γ R' γ x y B →
      ∀ (dx : Derivation Φ Γ₀ γ x B) (dy : Derivation Φ Γ₀ γ y B), denote J M dx ≤ denote J M dy)
    {k : Nat} {γ : BoundCtx τ k} {a b : Tm ν Φ k} {B : τ} (h : R' γ a b B)
    (da : Derivation Φ Γ γ a B) (db : Derivation Φ Γ γ b B) : denote J M da ≤ denote J M db := by
  have hpa := pack_hasType pe da.toHasType
  have hpb := pack_hasType pe db.toHasType
  rw [envObj_ty] at hpa hpb
  obtain ⟨dpa⟩ := Derivation.ofHasType hpa
  obtain ⟨dpb⟩ := Derivation.ofHasType hpb
  have hle := hP (.pack h da.toHasType db.toHasType) dpa dpb
  obtain ⟨dE⟩ := Derivation.ofHasType (OpenReflectionProofs.openAssemble_hasType (Φ := Φ) hΓ γ)
  obtain ⟨q, hq⟩ := Silmaril.Isotope.LetCase.Semantics.Categorical.denote_pure_factor J M pureInstr dE
    (OpenReflectionProofs.openAssemble_pure pe Γ k)
  let P := product (ctxProd Γ) (boundProd γ)
  let dσ : DerivSubst (Φ := Φ) (Γ := Γ) (BoundCtx.nil.snoc P) γ (fun _ => openAssembleTm Γ k) :=
    fun i => Fin.cases (motive := fun i => Derivation Φ Γ γ (openAssembleTm Γ k)
      ((BoundCtx.nil.snoc P).get i)) dE (fun j => j.elim0) i
  let q' : ∀ i, envObj M Γ γ ⟶ M.obj ((BoundCtx.nil.snoc P).get i) := fun i =>
    Fin.cases (motive := fun i => envObj M Γ γ ⟶ M.obj ((BoundCtx.nil.snoc P).get i)) q
      (fun j => j.elim0) i
  have hq' : ∀ i, denote J M (dσ i) = J.map (q' i) := fun i => by
    refine Fin.cases ?_ (fun j => j.elim0) i
    exact hq
  have e1 := Silmaril.Isotope.LetCase.Semantics.Categorical.denote_substAll_closed J M dpa dσ q' hq'
  have e2 := Silmaril.Isotope.LetCase.Semantics.Categorical.denote_substAll_closed J M dpb dσ q' hq'
  have eqa := Silmaril.Isotope.LetCase.Semantics.Categorical.denote_equiv J M cohν shared pureInstr
    (unpack_pack pe hΓ da.toHasType)
    (show Derivation Φ Γ γ (unpack Γ k (pack Γ a)) B from
      dpa.substAll (ρ := fun x : Empty => (x.elim : Tm ν Φ k)) (fun {x} _ => x.elim) dσ) da
  have eqb := Silmaril.Isotope.LetCase.Semantics.Categorical.denote_equiv J M cohν shared pureInstr
    (unpack_pack pe hΓ db.toHasType)
    (show Derivation Φ Γ γ (unpack Γ k (pack Γ b)) B from
      dpb.substAll (ρ := fun x : Empty => (x.elim : Tm ν Φ k)) (fun {x} _ => x.elim) dσ) db
  rw [← eqa, ← eqb, e1, e2]
  exact L.comp_mono le_rfl hle

end Semantic

variable {ε : Type} [HasEff Φ ε] (pe : ε) {R' : TypedRelation ν Φ τ}

/-- **Soundness**: refinement over the pullback of the packed closure holds in
every lawful model of the open theory, over any free context. -/
theorem modelValid_of_refinement {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n}
    {A : τ} (h : Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A) :
    OpenTheoryModelValid pe Γ R' β a b A := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh₀ cohν shared pureInstr hR' da db
  exact open_modelValid_of_refinement pe h V C J M L coh₀ cohν shared pureInstr
    (fun hc => CompletenessProofs.closure_valid pe J M L coh₀ pureInstr
      (fun hp dx dy => packed_valid J M L coh₀ hR' hp dx dy) hc) da db

/-- Over a name-resolved context, the models of the packed instances are exactly
the models of the open theory. -/
theorem modelValid_packed_iff {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} :
    OpenModelValid pe (PackedInstance Γ R') Γ β a b A ↔ OpenTheoryModelValid pe Γ R' β a b A := by
  constructor
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh₀ cohν shared pureInstr hR' da db
    exact hv V C J M L coh₀ cohν shared pureInstr
      (fun hp dx dy => packed_valid J M L coh₀ hR' hp dx dy) da db
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh₀ cohν shared pureInstr hP da db
    exact hv V C J M L coh₀ cohν shared pureInstr
      (fun h dx dy => valid_of_packed J M pe L cohν shared pureInstr hΓ hP h dx dy) da db

/-- **Completeness and soundness for an arbitrary open theory**, against its
own lawful models. -/
theorem refinement_iff_modelValid {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat}
    {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A) :
    Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A ↔
      OpenTheoryModelValid pe Γ R' β a b A :=
  (open_closure_refinement_iff_modelValid pe hΓ ha hb).trans (modelValid_packed_iff pe hΓ)

end Silmaril.Isotope.LetCase.Syntactic.OpenPackingProofs
