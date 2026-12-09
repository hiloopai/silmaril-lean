module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Thms
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Case.Thms
public import Silmaril.Semantics.Categories.Freyd.CentralUnit.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Ordered
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseIter.Monadic

/-! # Proofs: direct LetCase equations in distributive Freyd models -/

public section

universe v₁ v₂ u₁ u₂ u₃ u₄ u₅

namespace Silmaril.Isotope.LetCase.Semantics.Categorical.SoundnessProofs

open CategoryTheory CategoryTheory.Limits CategoryTheory.PremonoidalCategory
open CartesianMonoidalCategory (snd toUnit isTerminalTensorUnit)
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (extend duplicate caseWithContext splitMapCoprod)
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj envSnocIso boundVar)

local notation "bindContext" => Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]

local notation "U" => Functor.StrongPremonoidal.unitIso (J := J)

omit [HasFiniteCoproducts V] [HasFiniteCoproducts C] [DistributiveTensor V]
  [DistributivePremonoidalCategory C] in
theorem extend_snd [FreydCategory J] (h : IsCentral (U).hom) {R A : V}
    (f : J.obj R ⟶ J.obj A) :
    extend J f ≫ J.map (snd R A) = f := by
  simp only [extend, leftTensor, id_whiskerRight, Category.id_comp, Category.assoc]
  rw [FreydCategory.whiskerLeft_snd_of_unit_central J h, ← J.map_comp_assoc]
  simp [duplicate]

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [DistributiveFreydCategory J] in
theorem inverse_distributor_inr (R A B : V) :
    (R ◁ (coprod.inr : B ⟶ A ⨿ B)) ≫ (DistributiveTensor.leftIso R A B).inv = coprod.inr := by
  let d := DistributiveTensor.leftIso R A B
  have e : coprod.inr ≫ d.hom = (R ◁ (coprod.inr : B ⟶ A ⨿ B)) :=
    DistributiveTensor.inr_leftHom R A B
  rw [← e, Category.assoc]
  change _ ≫ d.hom ≫ d.inv = _
  rw [d.hom_inv_id, Category.comp_id]

theorem case_inr_context {R A B D : V} (e : J.obj R ⟶ J.obj B)
    (l : J.obj (R ⊗ A) ⟶ J.obj D) (r : J.obj (R ⊗ B) ⟶ J.obj D) :
    caseWithContext J (e ≫ J.map (coprod.inr : B ⟶ A ⨿ B)) l r = bindContext J e r := by
  simp only [caseWithContext, LetIter.ProofRelevant.Semantics.Categorical.bind,
    LetIter.Semantics.Categorical.extend_postmap J, Category.assoc,
    ← J.map_comp_assoc, inverse_distributor_inr, splitMapCoprod,
    map_inr_inv_coprodComparison_assoc, coprod.inr_desc]

omit [SymmetricCategory V] in
noncomputable def tensorEmptyIsInitial (R Z : V) (initial : IsInitial Z) : IsInitial (R ⊗ Z) := by
  have injections : (coprod.inl : R ⊗ Z ⟶ (R ⊗ Z) ⨿ (R ⊗ Z)) = coprod.inr := by
    apply (cancel_mono (DistributiveTensor.leftHom R Z Z)).mp
    rw [DistributiveTensor.inl_leftHom, DistributiveTensor.inr_leftHom,
      initial.hom_ext (coprod.inl : Z ⟶ Z ⨿ Z) coprod.inr]
  refine IsInitial.ofUniqueHom (fun X => snd R Z ≫ initial.to X) (fun X f => ?_)
  let g := snd R Z ≫ initial.to X
  exact (coprod.inl_desc f g).symm.trans
    ((congrArg (fun h => h ≫ coprod.desc f g) injections).trans (coprod.inr_desc f g))

variable {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)
  {ν : Type u₄} [DecidableEq ν]
  {Φ : Type u₅} [HasTy Φ τ] [InstructionModel J M Φ]

theorem denote_let_eta (h : IsCentral (U).hom)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (d : Derivation Φ Γ β t A) :
    denote J M (.let₁ d (.bv (ι := 0))) = denote J M d := by
  change bindContext J (denote J M d)
    (J.map (envSnocIso M Γ β A).hom ≫ J.map (boundVar M (Γ := Γ) (β := .snoc β A) 0)) =
    denote J M d
  have projection :
      (envSnocIso M Γ β A).hom ≫ boundVar M (Γ := Γ) (β := .snoc β A) 0 =
        snd (envObj M Γ β) (M.obj A) :=
    CartesianMonoidalCategory.associator_hom_snd_snd (LetIter.Semantics.Categorical.ctxObj M Γ)
      (LetIter.Semantics.Categorical.boundObj M β) (M.obj A)
  rw [← J.map_comp, projection]
  exact extend_snd J h _

theorem denote_unit_eta (h : IsCentral (U).hom)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n}
    (d : Derivation Φ Γ β t (unit : τ)) :
    denote J M (.let₁ d .unit) = denote J M d := by
  let A := (unit : τ)
  let R := envObj M Γ β
  change extend J (denote J M d) ≫
    (J.map (envSnocIso M Γ β A).hom ≫ J.map (toUnit _ ≫ M.unitIso.inv)) = denote J M d
  rw [← J.map_comp]
  have terminal : IsTerminal (M.obj A) := isTerminalTensorUnit.ofIso M.unitIso.symm
  have projection : (envSnocIso M Γ β A).hom ≫ (toUnit _ ≫ M.unitIso.inv) =
      snd R (M.obj A) := terminal.hom_ext _ _
  rw [projection]
  exact extend_snd J h _

/-- Empty elimination can sequence its scrutinee explicitly. -/
theorem denote_let_abort (h : IsCentral (U).hom) {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ n} (d : Derivation Φ Γ β t (empty : τ)) (A : τ) :
    denote J M (.let₁ d (.abort (C := A) (.bv (ι := 0)))) = denote J M (.abort (C := A) d) := by
  let p := J.map (M.emptyIsInitial.to (M.obj A))
  calc
    _ = denote J M (.let₁ d (.bv (ι := 0))) ≫ p := by
      simp only [denote, LetIter.ProofRelevant.Semantics.Categorical.bind]
      let e := extend J (denote J M d)
      let f := J.map (envSnocIso M Γ β (empty : τ)).hom
      let g := J.map (boundVar M (Γ := Γ) (β := .snoc β (empty : τ)) 0)
      exact ((Category.assoc e (f ≫ g) p).trans
        (congrArg (fun k => e ≫ k) (Category.assoc f g p))).symm
    _ = _ := congrArg (fun f => f ≫ p) (denote_let_eta J M h d)

theorem denote_case_beta_left {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {e : Tm ν Φ n} {l r : Tm ν Φ (n + 1)} {A B D : τ}
    (he : Derivation Φ Γ β e A) (hl : Derivation Φ Γ (.snoc β A) l D)
    (hr : Derivation Φ Γ (.snoc β B) r D) :
    denote J M (.case (.inl he) hl hr) = denote J M (.let₁ he hl) := by
  simp only [denote, Category.assoc, ← J.map_comp, Iso.inv_hom_id, Category.comp_id]
  exact LetIter.Semantics.Categorical.case_inl_context J _ _ _

theorem denote_case_beta_right {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {e : Tm ν Φ n} {l r : Tm ν Φ (n + 1)} {A B D : τ}
    (he : Derivation Φ Γ β e B) (hl : Derivation Φ Γ (.snoc β A) l D)
    (hr : Derivation Φ Γ (.snoc β B) r D) :
    denote J M (.case (.inr he) hl hr) = denote J M (.let₁ he hr) := by
  simp only [denote, Category.assoc, ← J.map_comp, Iso.inv_hom_id, Category.comp_id]
  exact case_inr_context J _ _ _

theorem denote_case_eta [FreydCategory.CentralUnit J]
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {e : Tm ν Φ n} {A B : τ}
    (he : Derivation Φ Γ β e (coprod A B)) :
    denote J M (.case he (.inl (.bv (ι := 0))) (.inr (.bv (ι := 0)))) = denote J M he := by
  let R := envObj M Γ β
  let i := M.coprodIso A B
  have l : (envSnocIso M Γ β A).hom ≫ boundVar M (Γ := Γ) (β := .snoc β A) 0 =
      snd R (M.obj A) := CartesianMonoidalCategory.associator_hom_snd_snd _ _ _
  have r : (envSnocIso M Γ β B).hom ≫ boundVar M (Γ := Γ) (β := .snoc β B) 0 =
      snd R (M.obj B) := CartesianMonoidalCategory.associator_hom_snd_snd _ _ _
  simp only [denote, ← J.map_comp_assoc, l, r]
  change caseWithContext J (denote J M he ≫ J.map i.hom)
    (J.map (snd R (M.obj A)) ≫ J.map (coprod.inl ≫ i.inv))
    (J.map (snd R (M.obj B)) ≫ J.map (coprod.inr ≫ i.inv)) = _
  rw [← J.map_comp, ← J.map_comp, LetIter.Semantics.Categorical.case_return_map J]
  have hdesc : coprod.desc (coprod.inl ≫ i.inv) (coprod.inr ≫ i.inv) = i.inv := by
    apply coprod.hom_ext <;> simp
  rw [hdesc, Category.assoc, ← J.map_comp, i.hom_inv_id, J.map_id, Category.comp_id]

theorem denote_emptyInitial {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b c : Tm ν Φ (n + 1)} {A A' B : τ}
    (d : Derivation Φ Γ β a (empty : τ))
    (l : Derivation Φ Γ (.snoc β A) b B) (r : Derivation Φ Γ (.snoc β A') c B) :
    denote J M (.let₁ (.abort d) l) = denote J M (.let₁ (.abort d) r) := by
  let R := envObj M Γ β
  let Z := M.obj (empty : τ)
  let init : IsInitial (J.obj (R ⊗ Z)) :=
    (tensorEmptyIsInitial R Z M.emptyIsInitial).isInitialObj J _
  let left : J.obj (R ⊗ Z) ⟶ J.obj (M.obj B) :=
    J.map (R ◁ M.emptyIsInitial.to (M.obj A)) ≫
      J.map (envSnocIso M Γ β A).hom ≫ denote J M l
  let right : J.obj (R ⊗ Z) ⟶ J.obj (M.obj B) :=
    J.map (R ◁ M.emptyIsInitial.to (M.obj A')) ≫
      J.map (envSnocIso M Γ β A').hom ≫ denote J M r
  simp only [denote, LetIter.ProofRelevant.Semantics.Categorical.bind,
    LetIter.Semantics.Categorical.extend_postmap J, Category.assoc]
  exact congrArg (fun k => extend J (denote J M d) ≫ k) (init.hom_ext left right)

/-! ## Congruence closure, abort sequencing and refinement -/

variable {ε : Type*} [HasEff Φ ε] {pe : ε}

/-- All congruence constructors of `Equiv` from soundness of its core axioms. -/
theorem denote_equiv_of_core (coherent : TypingCoherent J M ν Φ) {Γ : Ctx ν τ}
    (core : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ},
      CoreAxiom pe a b → ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A),
      denote J M da = denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Equiv pe Γ β a b A) : ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A),
      denote J M da = denote J M db := by
  have cmp : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
      (l : Derivation Φ Γ β a A) (r : Derivation Φ Γ β b A), denote J M l = denote J M r →
      ∀ (l' : Derivation Φ Γ β a A) (r' : Derivation Φ Γ β b A), denote J M l' = denote J M r' :=
    fun l r h l' r' => (coherent l' l).trans (h.trans (coherent r r'))
  induction h with
  | refl => exact coherent
  | symm _ ih => intro l r; exact (ih r l).symm
  | trans h _ ih₁ ih₂ =>
    obtain ⟨mid⟩ := Derivation.ofHasType h.hasType.2
    intro l r
    exact (ih₁ l mid).trans (ih₂ mid r)
  | unit => exact coherent
  | op ha iha =>
    obtain ⟨la⟩ := Derivation.ofHasType ha.hasType.1
    obtain ⟨ra⟩ := Derivation.ofHasType ha.hasType.2
    apply cmp (.op la) (.op ra)
    simp only [denote, iha la ra]
  | let₁ ha hb iha ihb =>
    obtain ⟨la⟩ := Derivation.ofHasType ha.hasType.1
    obtain ⟨ra⟩ := Derivation.ofHasType ha.hasType.2
    obtain ⟨lb⟩ := Derivation.ofHasType hb.hasType.1
    obtain ⟨rb⟩ := Derivation.ofHasType hb.hasType.2
    apply cmp (.let₁ la lb) (.let₁ ra rb)
    simp only [denote, iha la ra, ihb lb rb]
  | pair ha hb iha ihb =>
    obtain ⟨la⟩ := Derivation.ofHasType ha.hasType.1
    obtain ⟨ra⟩ := Derivation.ofHasType ha.hasType.2
    obtain ⟨lb⟩ := Derivation.ofHasType hb.hasType.1
    obtain ⟨rb⟩ := Derivation.ofHasType hb.hasType.2
    apply cmp (.pair la lb) (.pair ra rb)
    simp only [denote, iha la ra, ihb lb rb]
  | let₂ he hc ihe ihc =>
    obtain ⟨le⟩ := Derivation.ofHasType he.hasType.1
    obtain ⟨re⟩ := Derivation.ofHasType he.hasType.2
    obtain ⟨lc⟩ := Derivation.ofHasType hc.hasType.1
    obtain ⟨rc⟩ := Derivation.ofHasType hc.hasType.2
    apply cmp (.let₂ le lc) (.let₂ re rc)
    simp only [denote, ihe le re, ihc lc rc]
  | inl ha iha =>
    obtain ⟨la⟩ := Derivation.ofHasType ha.hasType.1
    obtain ⟨ra⟩ := Derivation.ofHasType ha.hasType.2
    apply cmp (.inl la) (.inl ra)
    simp only [denote, iha la ra]
  | inr hb ihb =>
    obtain ⟨lb⟩ := Derivation.ofHasType hb.hasType.1
    obtain ⟨rb⟩ := Derivation.ofHasType hb.hasType.2
    apply cmp (.inr lb) (.inr rb)
    simp only [denote, ihb lb rb]
  | case he hl hr ihe ihl ihr =>
    obtain ⟨le⟩ := Derivation.ofHasType he.hasType.1
    obtain ⟨re⟩ := Derivation.ofHasType he.hasType.2
    obtain ⟨ll⟩ := Derivation.ofHasType hl.hasType.1
    obtain ⟨rl⟩ := Derivation.ofHasType hl.hasType.2
    obtain ⟨lr⟩ := Derivation.ofHasType hr.hasType.1
    obtain ⟨rr⟩ := Derivation.ofHasType hr.hasType.2
    apply cmp (.case le ll lr) (.case re rl rr)
    simp only [denote, ihe le re, ihl ll rl, ihr lr rr]
  | abort ha iha =>
    obtain ⟨la⟩ := Derivation.ofHasType ha.hasType.1
    obtain ⟨ra⟩ := Derivation.ofHasType ha.hasType.2
    apply cmp (.abort la) (.abort ra)
    simp only [denote, iha la ra]
  | ax hax _ _ => exact core hax

/-- Abort sequencing holds directly, without iteration. -/
theorem denote_abortSequence [FreydCategory.CentralUnit J] (coherent : TypingCoherent J M ν Φ)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortSequence Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db := by
  have hc := FreydCategory.CentralUnit.unit_central (J := J)
  cases h with
  | sequence ha =>
    obtain ⟨d⟩ := Derivation.ofHasType ha
    exact (coherent da _).trans ((denote_let_abort J M hc d A).symm.trans (coherent _ db))
  | unsequence ha =>
    obtain ⟨d⟩ := Derivation.ofHasType ha
    exact (coherent da _).trans ((denote_let_abort J M hc d A).trans (coherent _ db))

omit [SymmetricPremonoidalCategory C] [DistributivePremonoidalCategory C] in
/-- The discrete hom preorder satisfies the order laws. -/
theorem discrete_freydLaws :
    letI : ∀ X Y : C, Preorder (X ⟶ Y) :=
      fun _ _ => { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ h k => h.trans k }
    Ordered.FreydLaws C := by
  let _ : ∀ X Y : C, Preorder (X ⟶ Y) :=
    fun _ _ => { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ h k => h.trans k }
  exact
    { comp_mono := fun {_ _ _ f f' g g'} (hf : f = f') (hg : g = g') =>
        (by subst hf hg; rfl : f ≫ g = f' ≫ g')
      whiskerLeft_mono := fun X {_ _ f g} (h : f = g) => (by subst h; rfl : X ◁ f = X ◁ g)
      desc_mono := fun {_ _ _ f f' g g'} (hf : f = f') (hg : g = g') =>
        (by subst hf hg; rfl : coprod.desc f g = coprod.desc f' g') }

/-- Repaired LetCase equivalence is sound whenever exact equivalence is. -/
theorem denote_abortEquiv_of_equiv [FreydCategory.CentralUnit J] (coherent : TypingCoherent J M ν Φ)
    {Γ : Ctx ν τ}
    (hEq : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, Equiv pe Γ β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da = denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : AbortEquiv pe Γ β a b A) (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da = denote J M db := by
  let _ : ∀ X Y : C, Preorder (X ⟶ Y) :=
    fun _ _ => { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ h k => h.trans k }
  exact Ordered.denote_le_of_refinement_proof J discrete_freydLaws M coherent hEq
    (fun hs dx dy => denote_abortSequence J M coherent hs dx dy) h da db

/-- Refinement over `R` and abort sequencing is sound in a lawful ordered
distributive Freyd model, given exact equational soundness and `R`. -/
theorem denote_le_of_abortRefinement [∀ X Y : C, Preorder (X ⟶ Y)] (L : Ordered.FreydLaws C)
    [FreydCategory.CentralUnit J] (coherent : TypingCoherent J M ν Φ) {Γ : Ctx ν τ}
    {R : TypedRelation ν Φ τ}
    (hEq : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, Equiv pe Γ β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da = denote J M db)
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : Refinement pe Γ (fun γ x y B => R γ x y B ∨ AbortSequence Γ γ x y B) β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) :
    denote J M da ≤ denote J M db :=
  Ordered.denote_le_of_refinement_proof J L M coherent hEq
    (fun hs dx dy => hs.elim (fun r => hR r dx dy)
      (fun s => le_of_eq (denote_abortSequence J M coherent s dx dy))) h da db

end Silmaril.Isotope.LetCase.Semantics.Categorical.SoundnessProofs

/-! ## Agreement with the embedding into LetIter -/

namespace Silmaril.Isotope.LetCase.Semantics.Categorical.SoundnessProofs.Embedded

open CategoryTheory CategoryTheory.Limits

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  {τ : Type u₃} [TypeFormers τ] (M : LetIter.Semantics.Categorical.TypeModel τ V)
  {ν : Type u₄} [DecidableEq ν]
  {Φ : Type u₅} [HasTy Φ τ] [LetIter.Semantics.Categorical.InstructionModel J M Φ]

/-- In a strong Elgot model, the embedded LetIter denotation is the direct one. -/
theorem denote_derivation {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {t : LetCase.LocallyNameless.Tm ν Φ n} {A : τ} (d : LetCase.LocallyNameless.Derivation Φ Γ β t A) :
    LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation d) = denote J M d := by
  induction d with
  | fv h => rfl
  | bv => rfl
  | op h ih => exact congrArg (· ≫ _) ih
  | let₁ h k ih ik =>
    exact congrArg₂ (fun x y => LetIter.ProofRelevant.Semantics.Categorical.bind J x (J.map _ ≫ y)) ih ik
  | unit => rfl
  | pair h k ih ik =>
    exact congrArg (· ≫ _) (congrArg₂ (LetIter.ProofRelevant.Semantics.Categorical.pair J) ih ik)
  | let₂ h k ih ik =>
    exact congrArg₂ (fun x y => LetIter.ProofRelevant.Semantics.Categorical.bind J x
      (J.map _ ≫ J.map _ ≫ y)) ih ik
  | inl h ih => exact congrArg (· ≫ _) ih
  | inr h ih => exact congrArg (· ≫ _) ih
  | case h l r ih il ir =>
    change LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J
      (LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation h) ≫ _)
      (J.map _ ≫ LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation l))
      (J.map _ ≫ LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation r)) = _
    rw [ih, il, ir]
    rfl
  | abort h ih => exact congrArg (· ≫ _) ih

omit [SymmetricPremonoidalCategory C] [DistributivePremonoidalCategory C] [ElgotCategory C] in
/-- The LetIter order laws restrict to the LetCase ones. -/
theorem freydLaws_of_laws [∀ X Y : C, Preorder (X ⟶ Y)]
    (L : LetIter.Semantics.Categorical.Ordered.Laws C) : Ordered.FreydLaws C :=
  ⟨L.comp_mono, L.whiskerLeft_mono, L.desc_mono⟩

end Silmaril.Isotope.LetCase.Semantics.Categorical.SoundnessProofs.Embedded
