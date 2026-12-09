module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Substitution
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Naturality.Thms

/-! # Proofs: the remaining LetCase core laws, without iteration -/

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LetCase.Semantics.Categorical.EquationProofs

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory PremonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj envSnocIso envPairHom
  boundVar dropSlot ctxObj boundObj bind_pre_map case_pre_map extend_map extend_comp
  extend_postmap retainLeft_pre_map bind_assoc_capture bind_assoc_reindex bind_case_capture
  case_bind_value)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical
  (extend retainLeft caseWithContext duplicate)
open SubstitutionProofs (liftEnvMap liftEnvMap_free renaming_vars_up dropSlot_free dropSlot_bound
  envPair_liftEnvMap envPairHom_expand denote_rename_along denote_lift)

variable {τ : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
  {Φ : Type v} [HasTy Φ τ] {Γ : Ctx ν τ}
  {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "Env" => envObj M Γ
local notation "pairArrow" => Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.pair
local notation "bindArrow" => Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind
local notation "tensorIso" => Functor.StrongPremonoidal.tensorIso (J := J)

theorem denote_underTwoBinders {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ (n + 2)} {D X A B : τ}
    (d : Derivation Φ Γ (.snoc (.snoc β A) B) t D) :
    J.map (envPairHom M Γ (.snoc β X) A B) ≫
        denote J M (d.rename (BoundCtx.Renaming.underTwoBinders β X A B)) =
      J.map (dropSlot M β X ▷ (M.obj A ⊗ M.obj B)) ≫
        J.map (envPairHom M Γ β A B) ≫ denote J M d := by
  let ρ := BoundCtx.Renaming.succ β X
  let p := dropSlot M (Γ := Γ) β X
  have hρ : BoundCtx.Renaming.underTwoBinders β X A B = (ρ.up A).up B := by
    have h : (BoundCtx.Renaming.underTwoBinders β X A B).toFun = ((ρ.up A).up B).toFun := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    have extensional (r s : BoundCtx.Renaming (.snoc (.snoc β A) B) (.snoc (.snoc (.snoc β X) A) B))
        (he : r.toFun = s.toFun) : r = s := by
      rcases r with ⟨f, hf⟩
      rcases s with ⟨g, hg⟩
      change f = g at he
      subst g
      rfl
    exact extensional _ _ h
  have hp : ∀ i, p ≫ boundVar M (Γ := Γ) i =
      boundVar M (Γ := Γ) (ρ.toFun i) ≫ eqToHom (congrArg M.obj (ρ.typed i)) :=
    fun i => (dropSlot_bound M (Γ := Γ) β X i).trans (Category.comp_id _).symm
  rw [hρ, denote_rename_along J M d _
    (liftEnvMap M (liftEnvMap M p A) B)
    (liftEnvMap_free M (liftEnvMap_free M (dropSlot_free M β X) A) B)
    (renaming_vars_up M _ _ (renaming_vars_up M ρ p hp A) B),
    ← J.map_comp_assoc, envPair_liftEnvMap, J.map_comp_assoc]

omit [DecidableEq ν] [SymmetricCategory V] [DistributiveTensor V] in
theorem snoc_newest {n : Nat} (β : BoundCtx τ n) (A : τ) :
    (envSnocIso M Γ β A).hom ≫ boundVar M (Γ := Γ) (β := .snoc β A) 0 =
      snd (envObj M Γ β) (M.obj A) :=
  associator_hom_snd_snd (ctxObj M Γ) (boundObj M β) (M.obj A)

omit [DecidableEq ν] in
theorem snoc_retain {n : Nat} {β : BoundCtx τ n} {A : τ} {B : V}
    (g : J.obj (M.obj A) ⟶ J.obj B) :
    J.map (envSnocIso M Γ β A).hom ≫
        extend J (J.map (boundVar M (Γ := Γ) (β := .snoc β A) 0) ≫ g) ≫
          J.map (dropSlot M β A ▷ B) =
      retainLeft J (R := envObj M Γ β) g := by
  let q : envObj M Γ (.snoc β A) ⟶ M.obj A := boundVar M 0
  change J.map (envSnocIso M Γ β A).hom ≫ extend J (J.map q ≫ g) ≫
    J.map (dropSlot M β A ▷ B) = _
  rw [extend_comp, extend_map, Category.assoc, ← retainLeft_pre_map, ← J.map_comp_assoc,
    ← J.map_comp_assoc]
  have h : (envSnocIso M Γ β A).hom ≫
      lift (𝟙 _) q ≫ (dropSlot M β A ▷ M.obj A) = 𝟙 _ := by
    apply hom_ext
    · simp [dropSlot]
    · simp [q, snoc_newest]
  rw [Category.assoc, h, J.map_id, Category.id_comp]

omit [DecidableEq ν] in
theorem snoc_rebind {n : Nat} {β : BoundCtx τ n} {A : τ} {B : V}
    (g : J.obj (envObj M Γ β ⊗ M.obj A) ⟶ J.obj B) :
    J.map (envSnocIso M Γ β A).hom ≫
        bindArrow J (J.map (boundVar M (Γ := Γ) (β := .snoc β A) 0))
          (J.map (dropSlot M β A ▷ M.obj A) ≫ g) = g := by
  let q : envObj M Γ (.snoc β A) ⟶ M.obj A := boundVar M 0
  have h := snoc_retain J M (Γ := Γ) (β := β) (A := A) (𝟙 (J.obj (M.obj A)))
  change J.map (envSnocIso M Γ β A).hom ≫ extend J (J.map q ≫ 𝟙 _) ≫
    J.map (dropSlot M β A ▷ M.obj A) = _ at h
  change J.map (envSnocIso M Γ β A).hom ≫ extend J (J.map q) ≫
    J.map (dropSlot M β A ▷ M.obj A) ≫ g = g
  simpa only [Category.comp_id, retainLeft, leftTensor, id_whiskerRight,
    Category.id_comp, whiskerLeft_id, Iso.inv_hom_id_assoc, Category.assoc] using
      congrArg (fun k => k ≫ g) h

theorem denote_bind_op {n : Nat} {β : BoundCtx τ n} {f : Φ}
    {a : Tm ν Φ n} {c : Tm ν Φ (n + 1)} {B : τ}
    (da : Derivation Φ Γ β a (instrSrc f))
    (dc : Derivation Φ Γ (.snoc β (instrTrg f)) c B) :
    denote J M (.let₁ (.op (f := f) da) dc) =
      denote J M (.let₁ da (.let₁ (.op (f := f) (.bv (ι := 0)))
        (dc.underBinder (X := instrSrc f)))) := by
  simp only [denote, denote_underBinder]
  unfold Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind
  rw [extend_comp]
  simpa only [Category.assoc] using
    (congrArg (fun k => extend J (denote J M da) ≫ k ≫
      J.map (envSnocIso M Γ β (instrTrg f)).hom ≫ denote J M dc)
      (snoc_retain J M (β := β) (A := instrSrc f) (InstructionModel.denote f))).symm

theorem denote_bind_let {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b c : Tm ν Φ (n + 1)} {A B D : τ}
    (central : IsCentral
      (J.map (duplicate (Env β)) ≫ (tensorIso (Env β) (Env β)).inv))
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ (.snoc β A) b B)
    (dc : Derivation Φ Γ (.snoc β B) c D) :
    denote J M (.let₁ (.let₁ da db) dc) =
      denote J M (.let₁ da (.let₁ db (dc.underBinder (X := A)))) := by
  rw [denote, denote, denote, denote, denote_underBinder]
  refine bind_assoc_reindex J central _ _ _ _ ?_ _
  simp [dropSlot]

theorem denote_bind_let_pair {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b : Tm ν Φ (n + 2)} {c : Tm ν Φ (n + 1)} {A B D F : τ}
    (central : IsCentral
      (J.map (duplicate (Env β)) ≫ (tensorIso (Env β) (Env β)).inv))
    (da : Derivation Φ Γ β a (product A B))
    (db : Derivation Φ Γ (.snoc (.snoc β A) B) b D)
    (dc : Derivation Φ Γ (.snoc β D) c F) :
    denote J M (.let₁ (.let₂ da db) dc) =
      denote J M (.let₂ da (.let₁ db
        ((dc.underBinder (X := A)).underBinder (X := B)))) := by
  let p := (𝟙 (Env β) ⊗ₘ (M.productIso A B).hom) ≫ envPairHom M Γ β A B
  let q := dropSlot M (Γ := Γ) (.snoc β A) B ≫ dropSlot M β A
  let k := J.map (envSnocIso M Γ β D).hom ≫ denote J M dc
  let dc' := dc.underBinder (X := A)
  let dc'' := dc'.underBinder (X := B)
  have project : p ≫ q = fst (Env β) (M.obj (product A B)) := by
    simp only [p, q, envPairHom_expand, dropSlot, Category.assoc, Iso.hom_inv_id_assoc,
      whiskerRight_fst_assoc, associator_inv_fst_fst, MonoidalCategory.id_tensorHom, whiskerLeft_fst]
  have lifted :
      J.map (envSnocIso M Γ (.snoc (.snoc β A) B) D).hom ≫ denote J M dc'' =
        J.map (q ▷ M.obj D) ≫ k := by
    rw [denote_underBinder, denote_underBinder, ← J.map_comp_assoc, ← MonoidalCategory.comp_whiskerRight]
  change bindArrow J (bindArrow J (denote J M da)
      (J.map (𝟙 (Env β) ⊗ₘ (M.productIso A B).hom) ≫ J.map (envPairHom M Γ β A B) ≫ denote J M db)) k =
    bindArrow J (denote J M da)
      (J.map (𝟙 (Env β) ⊗ₘ (M.productIso A B).hom) ≫ J.map (envPairHom M Γ β A B) ≫
        denote J M (.let₁ db dc''))
  rw [← J.map_comp_assoc, ← J.map_comp_assoc, bind_assoc_reindex J central _ p _ q project, denote, lifted]

omit [DecidableEq ν] in
theorem bind_pair_associator {R A B D : V}
    (central : IsCentral
      (J.map (duplicate R) ≫ (tensorIso R R).inv))
    (centralExtended : IsCentral
      (J.map (duplicate (R ⊗ A)) ≫ (tensorIso (R ⊗ A) (R ⊗ A)).inv))
    (f : J.obj R ⟶ J.obj A) (g : J.obj R ⟶ J.obj B)
    (k : J.obj (R ⊗ (A ⊗ B)) ⟶ J.obj D) :
    bindArrow J (pairArrow J f g) k = bindArrow J f
      (bindArrow J (J.map (fst R A) ≫ g) (J.map (α_ R A B).hom ≫ k)) := by
  let u := lift (fst (R ⊗ A) B ≫ snd R A) (snd (R ⊗ A) B)
  change bindArrow J (bindArrow J f (bindArrow J (J.map (fst R A) ≫ g) (J.map u))) k = _
  rw [bind_assoc_capture J central, bind_assoc_capture J centralExtended]
  have h : lift (𝟙 ((R ⊗ A) ⊗ B)) u ≫
      (fst (R ⊗ A) B ▷ (A ⊗ B)) ≫ (fst R A ▷ (A ⊗ B)) = (α_ R A B).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [u, Category.assoc]
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_map]
  rw [← J.map_comp_assoc (lift (𝟙 ((R ⊗ A) ⊗ B)) u),
    ← J.map_comp_assoc (lift (𝟙 ((R ⊗ A) ⊗ B)) u ≫ fst (R ⊗ A) B ▷ (A ⊗ B)),
    Category.assoc (lift (𝟙 ((R ⊗ A) ⊗ B)) u), h]

theorem denote_pair_beta {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {c : Tm ν Φ (n + 2)} {A B D : τ}
    (central : IsCentral
      (J.map (duplicate (Env β)) ≫ (tensorIso (Env β) (Env β)).inv))
    (centralExtended : IsCentral
      (J.map (duplicate (Env β ⊗ M.obj A)) ≫
        (tensorIso (Env β ⊗ M.obj A) (Env β ⊗ M.obj A)).inv))
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b B)
    (dc : Derivation Φ Γ (.snoc (.snoc β A) B) c D) :
    denote J M (.let₂ (.pair da db) dc) =
      denote J M (.let₁ da (.let₁ (db.lift (B := A)) dc)) := by
  let R := Env β
  let p := (M.productIso A B).hom
  let q := (M.productIso A B).inv
  let f := denote J M da
  let g := denote J M db
  let s := (envSnocIso M Γ β A).hom
  let t := (envSnocIso M Γ (.snoc β A) B).hom
  let k := J.map (envPairHom M Γ β A B) ≫ denote J M dc
  change extend J (pairArrow J f g ≫ J.map q) ≫ J.map (𝟙 R ⊗ₘ p) ≫ k =
    bindArrow J f (J.map s ≫ bindArrow J (denote J M (db.lift (B := A)))
      (J.map t ≫ denote J M dc))
  rw [extend_postmap, Category.assoc, ← J.map_comp_assoc, MonoidalCategory.id_tensorHom R p,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    J.map_id, Category.id_comp]
  change bindArrow J (pairArrow J f g) k = _
  rw [bind_pair_associator J central centralExtended, denote_lift, ← bind_pre_map,
    ← J.map_comp_assoc s (dropSlot M β A)]
  have drop : s ≫ dropSlot M β A = fst R (M.obj A) := by simp [s, dropSlot, R]
  have comparison : (α_ R (M.obj A) (M.obj B)).hom ≫ envPairHom M Γ β A B =
      (s ▷ M.obj B) ≫ t := by
    rw [envPairHom_expand, Iso.hom_inv_id_assoc]
  rw [drop]
  dsimp only [k]
  rw [← J.map_comp_assoc, comparison, J.map_comp_assoc]

theorem denote_bind_pair {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {c : Tm ν Φ (n + 2)} {A B D : τ}
    (da : Derivation Φ Γ β a (product A B))
    (dc : Derivation Φ Γ (.snoc (.snoc β A) B) c D) :
    denote J M (.let₂ da dc) =
      denote J M (.let₁ da (.let₂ (.bv (ι := 0))
        (dc.rename (BoundCtx.Renaming.underTwoBinders β (product A B) A B)))) := by
  let P := product A B
  let R := envObj M Γ β
  let S := envObj M Γ (.snoc β P)
  let q : S ⟶ M.obj P := boundVar M 0
  let p := (M.productIso A B).hom
  let d := dropSlot M (Γ := Γ) β P
  change bindArrow J (denote J M da)
      (J.map (𝟙 R ⊗ₘ p) ≫ J.map (envPairHom M Γ β A B) ≫ denote J M dc) =
    bindArrow J (denote J M da) (J.map (envSnocIso M Γ β P).hom ≫ bindArrow J (J.map q)
      (J.map (𝟙 S ⊗ₘ p) ≫ J.map (envPairHom M Γ (.snoc β P) A B) ≫
        denote J M (dc.rename (BoundCtx.Renaming.underTwoBinders β P A B))))
  have slide : (𝟙 S ⊗ₘ p) ≫ (d ▷ (M.obj A ⊗ M.obj B)) =
      (d ▷ M.obj P) ≫ (𝟙 R ⊗ₘ p) := by
    rw [MonoidalCategory.id_tensorHom S p, MonoidalCategory.id_tensorHom R p]
    exact MonoidalCategory.whisker_exchange d p
  rw [denote_underTwoBinders, ← J.map_comp_assoc (𝟙 S ⊗ₘ p), slide, J.map_comp_assoc, snoc_rebind]

theorem denote_bind_case {n : Nat} {β : BoundCtx τ n}
    {e : Tm ν Φ n} {l r : Tm ν Φ (n + 1)} {A B D : τ}
    (de : Derivation Φ Γ β e (coprod A B))
    (dl : Derivation Φ Γ (.snoc β A) l D) (dr : Derivation Φ Γ (.snoc β B) r D) :
    denote J M (.case de dl dr) =
      denote J M (.let₁ de (.case (.bv (ι := 0))
        (dl.underBinder (X := coprod A B)) (dr.underBinder (X := coprod A B)))) := by
  let S := coprod A B
  let q : envObj M Γ (.snoc β S) ⟶ M.obj S := boundVar M 0
  let p := (M.coprodIso A B).hom
  let s := (envSnocIso M Γ β S).hom
  let dl' := dl.underBinder (X := S)
  let dr' := dr.underBinder (X := S)
  change caseWithContext J (denote J M de ≫ J.map p)
      (J.map (envSnocIso M Γ β A).hom ≫ denote J M dl)
      (J.map (envSnocIso M Γ β B).hom ≫ denote J M dr) =
    bindArrow J (denote J M de) (J.map s ≫ caseWithContext J (J.map q ≫ J.map p)
      (J.map (envSnocIso M Γ (.snoc β S) A).hom ≫ denote J M dl')
      (J.map (envSnocIso M Γ (.snoc β S) B).hom ≫ denote J M dr'))
  rw [case_bind_value, denote_underBinder, denote_underBinder, ← case_pre_map]
  have hq : s ≫ q = snd (envObj M Γ β) (M.obj S) := snoc_newest M β S
  have hs : s ≫ dropSlot M β S = fst (envObj M Γ β) (M.obj S) := by simp [s, dropSlot]
  rw [← J.map_comp_assoc s q, hq, ← J.map_comp,
    ← J.map_comp_assoc (s ▷ M.obj A), ← J.map_comp_assoc (s ▷ M.obj B),
    ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, hs]

/-! ## All core laws -/

theorem typing_of_rename {τ' : Type u} [TypeFormers τ'] {ν' : Type w} [DecidableEq ν'] {Φ' : Type v} [HasTy Φ' τ']
    {Γ' : Ctx ν' τ'} {n m : Nat} {β : BoundCtx τ' n} {δ : BoundCtx τ' m}
    {t : Tm ν' Φ' n} {A : τ'} (ρ : BoundCtx.Renaming β δ) (d : HasType Φ' Γ' δ (t.rename ρ.toFun) A) :
    HasType Φ' Γ' β t A := by
  induction t generalizing m A with
  | fv x =>
    cases d with
    | fv h => exact .fv h
  | bv i =>
    cases d
    exact (ρ.typed i).symm ▸ HasType.bv (ι := i)
  | op f a ih =>
    cases d with
    | op h => exact .op (ih ρ h)
  | let₁ a b ih₁ ih₂ =>
    cases d with
    | let₁ ha hb => exact .let₁ (ih₁ ρ ha) (ih₂ (ρ.up _) hb)
  | unit =>
    cases d
    exact .unit
  | pair a b ih₁ ih₂ =>
    cases d with
    | pair ha hb => exact .pair (ih₁ ρ ha) (ih₂ ρ hb)
  | let₂ a b ih₁ ih₂ =>
    cases d with
    | let₂ ha hb => exact .let₂ (ih₁ ρ ha) (ih₂ ((ρ.up _).up _) hb)
  | inl a ih =>
    cases d with
    | inl h => exact .inl (ih ρ h)
  | inr a ih =>
    cases d with
    | inr h => exact .inr (ih ρ h)
  | case e l r ihe ihl ihr =>
    cases d with
    | case he hl hr =>
      exact .case (ihe ρ he) (ihl (ρ.up _) hl) (ihr (ρ.up _) hr)
  | abort a ih =>
    cases d with
    | abort h => exact .abort (ih ρ h)

variable [FreydCategory.CentralUnit J]
variable {ε : Type*} [HasEff Φ ε] {pe : ε}

omit [DecidableEq ν] [FreydCategory.CentralUnit J] in
theorem diagonal_of_shared
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (R : V) :
    IsCentral (J.map (duplicate R) ≫ (tensorIso R R).inv) := by
  obtain ⟨e, h⟩ := shared R R
  exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J R e h

/-- Every LetCase core law holds directly. -/
theorem denote_core (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (hax : CoreAxiom pe a b) (l : Derivation Φ Γ β a A) (r : Derivation Φ Γ β b A) :
    denote J M l = denote J M r := by
  have hc := FreydCategory.CentralUnit.unit_central (J := J)
  have cmp : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
      (l : Derivation Φ Γ β a A) (r : Derivation Φ Γ β b A), denote J M l = denote J M r →
      ∀ (l' : Derivation Φ Γ β a A) (r' : Derivation Φ Γ β b A), denote J M l' = denote J M r' :=
    fun l r h l' r' => (coherent l' l).trans (h.trans (coherent r r'))
  cases hax with
  | structural h =>
    cases h with
    | letBeta hp =>
      cases l with
      | let₁ da db =>
        exact (SubstitutionProofs.denote_let_beta J M pureInstr da db hp).trans (coherent _ r)
    | letEta a =>
      exact cmp _ _ (SoundnessProofs.denote_let_eta J M hc r) l r
    | unitEta a =>
      cases l with
      | let₁ da d =>
        cases d
        exact cmp _ _ (SoundnessProofs.denote_unit_eta J M hc r) _ r
    | pairBeta a b c =>
      cases r with
      | let₁ da d =>
        cases d with
        | let₁ weakened dc =>
          obtain ⟨db⟩ := Derivation.ofHasType
            (typing_of_rename (Φ' := Φ) (Γ' := Γ) (t := b) (BoundCtx.Renaming.succ β _)
              weakened.toHasType)
          exact cmp _ _ (denote_pair_beta J M
            (diagonal_of_shared J shared _) (diagonal_of_shared J shared _) da db dc) l _
    | pairEta a =>
      cases l with
      | let₂ da dp =>
        cases dp with
        | pair d₁ d₂ =>
          cases d₁
          cases d₂
          exact (SubstitutionProofs.denote_pair_eta J M da).trans (coherent _ r)
    | caseBetaL e left right =>
      cases r with
      | let₁ de dl =>
        cases l with
        | case _ _ dr =>
          exact cmp _ _ (SoundnessProofs.denote_case_beta_left J M de dl dr) _ _
    | caseBetaR e left right =>
      cases r with
      | let₁ de dr =>
        cases l with
        | case _ dl _ =>
          exact cmp _ _ (SoundnessProofs.denote_case_beta_right J M de dl dr) _ _
    | caseEta e =>
      cases l with
      | case de dl dr =>
        cases dl with
        | inl d =>
          exact cmp _ _ (SoundnessProofs.denote_case_eta J M r) _ r
    | emptyInitial a b c =>
      cases l with
      | let₁ dl db =>
        cases r with
        | let₁ dr dc =>
          cases dl with
          | abort de =>
            cases dr with
            | abort de' =>
              exact cmp _ _ (SoundnessProofs.denote_emptyInitial J M de db dc) _ _
  | sequencing h =>
    cases h with
    | bindOp a c =>
      cases l with
      | let₁ op dc =>
        cases op with
        | op da => exact (denote_bind_op J M da dc).trans (coherent _ r)
    | bindLet a b c =>
      cases l with
      | let₁ inner dc =>
        cases inner with
        | let₁ da db =>
          exact (denote_bind_let J M (diagonal_of_shared J shared _) da db dc).trans
            (coherent _ r)
    | bindLetPair e c d =>
      cases l with
      | let₁ inner dd =>
        cases inner with
        | let₂ de dc =>
          exact (denote_bind_let_pair J M (diagonal_of_shared J shared _) de dc dd).trans
            (coherent _ r)
    | bindLetCase e l' r' d =>
      cases l with
      | let₁ inner dd =>
        cases inner with
        | case de dl dr =>
          exact (denote_bindLetCase J M (diagonal_of_shared J shared _) de dl dr dd).trans
            (coherent _ r)
    | bindPair a c =>
      cases l with
      | let₂ da dc => exact (denote_bind_pair J M da dc).trans (coherent _ r)
    | bindCase e l' r' =>
      cases l with
      | case de dl dr => exact (denote_bind_case J M de dl dr).trans (coherent _ r)

/-- **Exact LetCase equivalence is sound**, without iteration. -/
theorem denote_equiv (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Equiv pe Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  SoundnessProofs.denote_equiv_of_core J M coherent
    (fun hax l r => denote_core J M coherent shared pureInstr hax l r) h da db

/-- **Repaired LetCase equivalence is sound**, without iteration. -/
theorem denote_abortEquiv (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortEquiv pe Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db :=
  SoundnessProofs.denote_abortEquiv_of_equiv J M coherent
    (fun h da db => denote_equiv J M coherent shared pureInstr h da db) h da db

/-- **Repaired LetCase refinement is sound** in lawful ordered distributive
Freyd models, without iteration. -/
theorem denote_le_of_refinement [∀ X Y : C, Preorder (X ⟶ Y)] (L : Ordered.FreydLaws C)
    (coherent : TypingCoherent J M ν Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S), tensorIso R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {R : TypedRelation ν Φ τ}
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Refinement pe Γ (fun γ x y B => R γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da ≤ denote J M db :=
  SoundnessProofs.denote_le_of_abortRefinement J M L coherent
    (fun h da db => denote_equiv J M coherent shared pureInstr h da db) hR h da db

end Silmaril.Isotope.LetCase.Semantics.Categorical.EquationProofs
