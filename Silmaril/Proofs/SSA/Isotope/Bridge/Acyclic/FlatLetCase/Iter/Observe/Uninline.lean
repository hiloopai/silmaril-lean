module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute

/-! # Proofs: reifying a split row as a flat graph -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

section Reindex

variable {n n₂ exits : Nat} {D : Fin exits → Ty α} (σ : Fin n → Fin n₂) (R : Fin n → Ty α) (R₂ : Fin n₂ → Ty α)
  (hσ : ∀ i, R₂ (σ i) = R i)

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "S'" => packedExitType (List.ofFn R₂)

/-- **The state map** of a row embedding: injection `i` to injection `σ i`. -/
def injTm : ITm Empty Φ 1 := caseTree n fun i => Positional.Iter.inj (σ i).val (.bv 0)

/-- Post-composition of a block's result with the state map. -/
def postMap : ITm Empty Φ 1 := .case (.bv 0) (.inl (.bv 0)) (.inr (pl (.bv 0) (injTm (Φ := Φ) σ)))

omit [HasEff Φ ε] in
include hσ in
theorem injTm_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (injTm (Φ := Φ) σ) S' :=
  caseTree_hasType n R _ fun i => inj_hasType n₂ R₂ (σ i) (by rw [hσ]; exact .bv)

omit [HasEff Φ ε] in
include hσ in
theorem postMap_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod PB S)) (postMap (Φ := Φ) σ)
      (Silmaril.coprod PB S') :=
  .case .bv (.inl .bv) (.inr (pl_hasType .bv (injTm_hasType σ R R₂ hσ)))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_postMap {k : Nat} :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (postMap (Φ := Φ) σ) =
      .case (.bv 0) (.inl (.bv 0)) (.inr (caseTree n fun i => Positional.Iter.inj (σ i).val (.bv 0))) := by
  have h : ITm.bsubst (ITm.upSub fun _ : Fin 1 => (.bv 0 : ITm Empty Φ (k + 1)))
      (pl (.bv 0 : ITm Empty Φ 2) (injTm (Φ := Φ) σ)) =
      caseTree n fun i => Positional.Iter.inj (σ i).val (.bv 0) := by
    rw [bsubst_pl]
    exact pl_caseTree n _
  show ITm.case _ _ (.inr (ITm.bsubst _ _)) = _
  rw [h]
  rfl

include hσ in
/-- **A block's result, post-composed with the state map, is the reindexed
block**, natively. Exits are unchanged. -/
theorem reindex_equiv :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
      Equiv pe Γ₀ γ (.let₁ (flatTm f) (pl (.bv 0) (postMap (Φ := Φ) σ))) (flatTm (f.reindex σ))
        (flatTy R₂ D) := by
  intro m γ f w
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (flatTy R D))
      (pl (.bv 0) (postMap (Φ := Φ) σ)) (flatTy R₂ D) :=
    pl_hasType .bv (postMap_hasType σ R R₂ hσ)
  induction w with
  | @br k δ i a =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append R D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have hX := flatTm_hasType' (Body.br (L := append R D) (γ := δ) i a)
    have hl : HasType Φ Γ₀ (δ.snoc PB) (.inl (.bv 0) : ITm Empty Φ (k + 1)) (flatTy R₂ D) := .inl .bv
    have hT : HasType Φ Γ₀ (δ.snoc S) (caseTree n fun i => Positional.Iter.inj (σ i).val (.bv 0)) S' :=
      caseTree_hasType n R _ fun i => inj_hasType n₂ R₂ (σ i) (by rw [hσ]; exact .bv)
    have hr : HasType Φ Γ₀ (δ.snoc S) (.inr (caseTree n fun i => Positional.Iter.inj (σ i).val (.bv 0)))
        (flatTy R₂ D) := .inr hT
    have eB := Equiv.bindCase (pureEff := pe) hX hl hr
    have hu : ITm.underBinder (.inr (caseTree n fun i => Positional.Iter.inj (σ i).val (.bv 0)) :
        ITm Empty Φ (k + 1)) = .inr (caseTree n fun i => Positional.Iter.inj (σ i).val (.bv 0)) :=
      congrArg ITm.inr (underBinder_caseTree n _)
    have hi : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (k + 1)) = .inl (.bv 0) := rfl
    rw [hu, hi] at eB
    rw [pl_postMap]
    by_cases h : i.val < n
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hroute' : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).reindex σ) =
          .inr (Positional.Iter.inj (σ ⟨i.val, h⟩).val (Morphism.CaseIter.embed a.1)) := by
        simp [Flat.reindex, reindexLabel, flatTm, routeTm, h]
      have ha' : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R ⟨i.val, h⟩) := by
        have e : append R D i = R ⟨i.val, h⟩ := SSA.FiniteSum.append_left R D ⟨i.val, h⟩
        rw [← e]
        exact ha
      have hj := inj_hasType n R ⟨i.val, h⟩ ha'
      rw [hroute] at eB ⊢
      rw [hroute']
      have e₁ := Equiv.caseBetaR (pureEff := pe) hj hl hr
      have e₂ := let_inr_comm (pe := pe) (A := PB) hj hT
      have e₃ := let_inj_caseTree (pe := pe) n R (fun i => Positional.Iter.inj (σ i).val (.bv 0)) (fun i => inj_hasType n₂ R₂ (σ i) (by rw [hσ]; exact .bv)) ⟨i.val, h⟩ ha'
      rw [pl_inj_bv] at e₃
      have e₄ := let_inj (pe := pe) ha' n₂ R₂ (σ ⟨i.val, h⟩) (hσ _)
      exact eB.symm.trans (e₁.trans (e₂.trans (.inr (e₃.trans e₄))))
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hroute' : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).reindex σ) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [Flat.reindex, reindexLabel, flatTm, routeTm, h]
      rw [hroute] at eB hX ⊢
      rw [hroute']
      cases hX with
      | inl hY =>
        exact eB.symm.trans ((Equiv.caseBetaL hY hl hr).trans (let_inl hY))
  | @let₁ k δ A a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) A := Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := Equiv.bindLet (pureEff := pe) ha (flatTm_hasType' tail) hd
    rw [underBinder_pl] at e
    exact e.trans (.let₁ (.refl ha) ih)
  | @let₂ k δ A B a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (Silmaril.product A B) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := Equiv.bindLetPair (pureEff := pe) ha (flatTm_hasType' tail) hd
    rw [underBinder_pl, underBinder_pl] at e
    exact e.trans (.let₂ (.refl ha) ih)
  | @case k δ A B e l r left right ihl ihr =>
    have he : HasType Φ Γ₀ δ (Morphism.CaseIter.embed e.1) (Silmaril.coprod A B) :=
      Morphism.CaseIter.embed_hasType e.2.toHasType
    have c := Equiv.bindLetCase (pureEff := pe) he (flatTm_hasType' left) (flatTm_hasType' right) hd
    rw [underBinder_pl] at c
    exact c.trans (.case (.refl he) ihl ihr)

end Reindex

section Segment

variable {n₂ exits : Nat} {D : Fin exits → Ty α} {M : Ty α} (t : Fin n₂) (R₂ : Fin n₂ → Ty α) (hM : R₂ t = M)

local notation "PB" => packedExitType (List.ofFn D)

/-- Continue at row `t`, exits unchanged. -/
def toRowMap : ITm Empty Φ 1 := .case (.bv 0) (.inl (.bv 0)) (.inr (Positional.Iter.inj t.val (.bv 0)))

include hM in
/-- **A segment's phase, continuing to row `t`, is the segment placed as a
block jumping to row `t`**, natively. -/
theorem seg_reindex_equiv :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (1 + exits) m}, Body Φ (append ![M] D) γ f →
      Equiv pe Γ₀ γ (.let₁ (Morphism.CaseIter.embed (segL f)) (pl (.bv 0) (toRowMap (Φ := Φ) t)))
        (flatTm (f.reindex fun _ => t)) (flatTy R₂ D) := by
  intro m γ f w
  have hQ : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod PB M)) (toRowMap (Φ := Φ) t)
      (flatTy R₂ D) :=
    .case .bv (.inl .bv) (.inr (inj_hasType n₂ R₂ t (by rw [hM]; exact .bv)))
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (Silmaril.coprod PB M))
      (pl (.bv 0) (toRowMap (Φ := Φ) t)) (flatTy R₂ D) := pl_hasType .bv hQ
  have hpl : ∀ {k : Nat}, pl (.bv 0 : ITm Empty Φ (k + 1)) (toRowMap (Φ := Φ) t) =
      .case (.bv 0) (.inl (.bv 0)) (.inr (Positional.Iter.inj t.val (.bv 0))) := by
    intro k
    simp only [pl, toRowMap, ITm.bsubst, ITm.upSub, Fin.cases_zero, bsubst_inj]
  induction w with
  | @br k δ i a =>
    have ha₀ : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append ![M] D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have hX := segTm_hasType (D := D) (Body.br (L := append ![M] D) (γ := δ) i a)
    have hl : HasType Φ Γ₀ (δ.snoc PB) (.inl (.bv 0) : ITm Empty Φ (k + 1)) (flatTy R₂ D) := .inl .bv
    have hT : HasType Φ Γ₀ (δ.snoc M) (Positional.Iter.inj t.val (.bv 0)) (packedExitType (List.ofFn R₂)) :=
      inj_hasType n₂ R₂ t (by rw [hM]; exact .bv)
    have hr : HasType Φ Γ₀ (δ.snoc M) (.inr (Positional.Iter.inj t.val (.bv 0))) (flatTy R₂ D) := .inr hT
    have eB := Equiv.bindCase (pureEff := pe) hX hl hr
    have hu : ITm.underBinder (.inr (Positional.Iter.inj t.val (.bv 0)) : ITm Empty Φ (k + 1)) =
        .inr (Positional.Iter.inj t.val (.bv 0)) := by
      simp only [ITm.underBinder, ITm.rename]
      rw [← ITm.bsubst_bv_eq_rename, bsubst_inj]
      rfl
    have hi : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (k + 1)) = .inl (.bv 0) := rfl
    rw [hu, hi] at eB
    rw [hpl]
    by_cases h : i.val = 0
    · have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) M := by
        have h₂ := append_head (M := M) (D := D) i h
        revert ha₀
        generalize Morphism.CaseIter.embed a.1 = u
        rw [h₂]
        exact id
      have hseg : Morphism.CaseIter.embed (segL (Flat.br i a.1 : Flat Φ (1 + exits) k)) =
          .inr (Morphism.CaseIter.embed a.1) := by
        simp only [segL, h, ↓reduceIte]
        rfl
      have hroute : flatTm ((Flat.br i a.1 : Flat Φ (1 + exits) k).reindex fun _ => t) =
          .inr (Positional.Iter.inj t.val (Morphism.CaseIter.embed a.1)) := by
        simp [Flat.reindex, reindexLabel, flatTm, routeTm, h]
      rw [hseg] at eB ⊢
      rw [hroute]
      have e₁ := Equiv.caseBetaR (pureEff := pe) ha hl hr
      have e₂ := let_inr_comm (pe := pe) (A := PB) ha hT
      have e₃ := let_inj (pe := pe) ha n₂ R₂ t hM
      exact eB.symm.trans (e₁.trans (e₂.trans (.inr e₃)))
    · have hseg : Morphism.CaseIter.embed (segL (Flat.br i a.1 : Flat Φ (1 + exits) k)) =
          .inl (Positional.Iter.inj (i.val - 1) (Morphism.CaseIter.embed a.1)) := by
        simp only [segL, h, ↓reduceIte, Morphism.CaseIter.embed, embed_injL]
      have hroute : flatTm ((Flat.br i a.1 : Flat Φ (1 + exits) k).reindex fun _ => t) =
          .inl (Positional.Iter.inj (i.val - 1) (Morphism.CaseIter.embed a.1)) := by
        have h' : ¬ i.val < 1 := by omega
        simp [Flat.reindex, reindexLabel, flatTm, routeTm, h']
      rw [hseg] at eB hX ⊢
      rw [hroute]
      cases hX with
      | inl hY =>
        exact eB.symm.trans ((Equiv.caseBetaL hY hl hr).trans (let_inl hY))
  | @let₁ k δ A a u tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) A := Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := Equiv.bindLet (pureEff := pe) ha (segTm_hasType tail) hd
    rw [underBinder_pl] at e
    exact e.trans (.let₁ (.refl ha) ih)
  | @let₂ k δ A B a u tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (Silmaril.product A B) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := Equiv.bindLetPair (pureEff := pe) ha (segTm_hasType tail) hd
    rw [underBinder_pl, underBinder_pl] at e
    exact e.trans (.let₂ (.refl ha) ih)
  | @case k δ A B e l r left right ihl ihr =>
    have he : HasType Φ Γ₀ δ (Morphism.CaseIter.embed e.1) (Silmaril.coprod A B) :=
      Morphism.CaseIter.embed_hasType e.2.toHasType
    have c := Equiv.bindLetCase (pureEff := pe) he (segTm_hasType left) (segTm_hasType right) hd
    rw [underBinder_pl] at c
    exact c.trans (.case (.refl he) ihl ihr)

end Segment

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
