module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenRow.Thms

/-! # Proofs: expanding a row along its sum parameter -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

/-- **Coprod eta**: a term reading a sum is the case on that sum of its two
instances. -/
theorem coprod_eta {B C T : Ty α} {t : ITm Empty Φ 1}
    (ht : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)) t T) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)) t
      (.case (.bv 0) (pl (.inl (.bv 0)) t) (pl (.inr (.bv 0)) t)) T := by
  have hd : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)).snoc (Silmaril.coprod B C))
      (pl (.bv 0) t) T := pl_hasType .bv ht
  have e₀ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0)) hd
  rw [show ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) t) (.bv 0) = t by
    simp only [ITm.instantiate, bsubst_pl]
    exact LetIter.LocallyNameless.Regroup.pl_bv_zero t] at e₀
  have hx : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)) (.bv 0)
      (Silmaril.coprod B C) := .bv
  have e₁ : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C))
      (.let₁ (.case (.bv 0) (.inl (.bv 0)) (.inr (.bv 0))) (pl (.bv 0) t)) (.let₁ (.bv 0) (pl (.bv 0) t)) T :=
    .let₁ (Equiv.caseEta hx) (.refl hd)
  have e₂ := Equiv.bindLetCase (pureEff := pe) hx
    (.inl .bv : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)).snoc B) (.inl (.bv 0))
      (Silmaril.coprod B C))
    (.inr .bv : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)).snoc C) (.inr (.bv 0))
      (Silmaril.coprod B C)) hd
  rw [underBinder_pl] at e₂
  have side : ∀ {A : Ty α} {x : ITm Empty Φ 2} (hx' : HasType Φ Γ₀
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)).snoc A) x (Silmaril.coprod B C)) (_ : Pure pe x),
      Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B C)).snoc A) (.let₁ x (pl (.bv 0) t))
        (pl x t) T := fun hx' hp => by
    have c := Equiv.letBeta (pureEff := pe) hp hx' (pl_hasType (.bv (ι := 0)) ht)
    rwa [show ∀ x : ITm Empty Φ 2, ITm.instantiate (pl (.bv 0 : ITm Empty Φ 3) t) x = pl x t from fun x => by
      simp only [ITm.instantiate, bsubst_pl]; rfl] at c
  exact e₀.symm.trans (e₁.symm.trans (e₂.trans (.case (.refl hx) (side (.inl .bv) (.inl .bv))
    (side (.inr .bv) (.inr .bv)))))

section Expand

variable {n n₂ exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} {R₂ : Fin n₂ → Ty α}
  (j : Fin n) (τ : Fin n → Fin n₂) (jL jR : Fin n₂)
  (hτ : ∀ k, k ≠ j → R₂ (τ k) = R k) (hj : R j = Silmaril.coprod (R₂ jL) (R₂ jR))

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "S₂" => packedExitType (List.ofFn R₂)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem expand_bsubst : ∀ {m k : Nat} (σ : Fin m → LetCase.LocallyNameless.Tm Empty Φ k) (f : Flat Φ (n + exits) m),
    (f.expand j τ jL jR).bsubst σ = (f.bsubst σ).expand j τ jL jR
  | _, _, σ, .br i a => by
    by_cases h : i.val < n
    · by_cases hc : i.val = j.val
      · simp [Flat.expand, Flat.bsubst, hc, dispatchLR, LetCase.LocallyNameless.Tm.bsubst,
          LetCase.LocallyNameless.Tm.upSub]
      · simp [Flat.expand, Flat.bsubst, h, hc]
    · simp [Flat.expand, Flat.bsubst, h]
  | _, _, σ, .let₁ a b => by simp only [Flat.expand, Flat.bsubst, expand_bsubst _ b]
  | _, _, σ, .let₂ a b => by simp only [Flat.expand, Flat.bsubst, expand_bsubst _ b]
  | _, _, σ, .case e l r => by simp only [Flat.expand, Flat.bsubst, expand_bsubst _ l, expand_bsubst _ r]

/-- The state map at row `k`: row `j` cases on its payload. -/
def xBranch (k : Fin n) : ITm Empty Φ 1 :=
  if k = j then .case (.bv 0) (Positional.Iter.inj jL.val (.bv 0)) (Positional.Iter.inj jR.val (.bv 0))
  else Positional.Iter.inj (τ k).val (.bv 0)

def xTm : ITm Empty Φ 1 := caseTree n (xBranch (Φ := Φ) j τ jL jR)

def xPost : ITm Empty Φ 1 := .case (.bv 0) (.inl (.bv 0)) (.inr (pl (.bv 0) (xTm (Φ := Φ) j τ jL jR)))

include hτ hj in
omit [HasEff Φ ε] in
theorem xBranch_hasType (k : Fin n) :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (xBranch (Φ := Φ) j τ jL jR k) S₂ := by
  unfold xBranch
  by_cases h : k = j
  · simp only [h, ↓reduceIte]
    have hb : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (.bv 0)
        (Silmaril.coprod (R₂ jL) (R₂ jR)) :=
      (congrArg (HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (.bv 0)) hj).mp .bv
    exact .case hb (inj_hasType n₂ R₂ jL .bv) (inj_hasType n₂ R₂ jR .bv)
  · simp only [h, ↓reduceIte]
    exact inj_hasType n₂ R₂ (τ k) (by rw [hτ k h]; exact .bv)

theorem xBranch_pure (k : Fin n) : Pure pe (xBranch (Φ := Φ) j τ jL jR k) := by
  unfold xBranch
  split
  · exact .case .bv (inj_pure _) (inj_pure _)
  · exact inj_pure _

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_xPost {k : Nat} :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (xPost (Φ := Φ) j τ jL jR) =
      .case (.bv 0) (.inl (.bv 0)) (.inr (caseTree n (xBranch (Φ := Φ) j τ jL jR))) := by
  have h : ITm.bsubst (ITm.upSub fun _ : Fin 1 => (.bv 0 : ITm Empty Φ (k + 1)))
      (pl (.bv 0 : ITm Empty Φ 2) (xTm (Φ := Φ) j τ jL jR)) = caseTree n (xBranch (Φ := Φ) j τ jL jR) := by
    rw [bsubst_pl]
    exact pl_caseTree n _
  show ITm.case _ _ (.inr (ITm.bsubst _ _)) = _
  rw [h]
  rfl

include hτ hj in
omit [HasEff Φ ε] in
theorem xPost_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod PB S)) (xPost (Φ := Φ) j τ jL jR)
      (Silmaril.coprod PB S₂) :=
  .case .bv (.inl .bv) (.inr (pl_hasType .bv (caseTree_hasType n R _ (xBranch_hasType j τ jL jR hτ hj))))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_disp {k : Nat} :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (.case (.bv 0) (Positional.Iter.inj jL.val (.bv 0))
      (Positional.Iter.inj jR.val (.bv 0)) : ITm Empty Φ 1) =
      .case (.bv 0) (Positional.Iter.inj jL.val (.bv 0)) (Positional.Iter.inj jR.val (.bv 0)) := by
  simp only [pl, ITm.bsubst]
  rw [bsubst_inj, bsubst_inj]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem plL_eq {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}
    (hL : g₂.block jL = ((g.block j).bsubst fun _ => .inl (.bv 0)).expand j τ jL jR) :
    pl (.inl (.bv 0) : ITm Empty Φ 2) (flatTm ((g.block j).expand j τ jL jR)) =
      pl (.bv 0 : ITm Empty Φ 2) (flatTm (g₂.block jL)) := by
  rw [hL]
  have e₁ : pl (.inl (.bv 0) : ITm Empty Φ 2) (flatTm ((g.block j).expand j τ jL jR)) =
      flatTm (((g.block j).expand j τ jL jR).bsubst fun _ => .inl (.bv 0)) :=
    flatTm_bsubst' (fun _ => (.inl (.bv 0) : LetCase.LocallyNameless.Tm Empty Φ 2)) _
  have e₂ : pl (.bv 0 : ITm Empty Φ 2) (flatTm (((g.block j).bsubst fun _ => (.inl (.bv 0) :
      LetCase.LocallyNameless.Tm Empty Φ 1)).expand j τ jL jR)) =
      flatTm ((((g.block j).bsubst fun _ => (.inl (.bv 0) : LetCase.LocallyNameless.Tm Empty Φ 1)).expand j τ jL jR).bsubst
        fun _ => .bv 0) := flatTm_bsubst' (fun _ => (.bv 0 : LetCase.LocallyNameless.Tm Empty Φ 2)) _
  rw [e₁, e₂, expand_bsubst, expand_bsubst, Flat.bsubst_comp']
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem plR_eq {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}
    (hR : g₂.block jR = ((g.block j).bsubst fun _ => .inr (.bv 0)).expand j τ jL jR) :
    pl (.inr (.bv 0) : ITm Empty Φ 2) (flatTm ((g.block j).expand j τ jL jR)) =
      pl (.bv 0 : ITm Empty Φ 2) (flatTm (g₂.block jR)) := by
  rw [hR]
  have e₁ : pl (.inr (.bv 0) : ITm Empty Φ 2) (flatTm ((g.block j).expand j τ jL jR)) =
      flatTm (((g.block j).expand j τ jL jR).bsubst fun _ => .inr (.bv 0)) :=
    flatTm_bsubst' (fun _ => (.inr (.bv 0) : LetCase.LocallyNameless.Tm Empty Φ 2)) _
  have e₂ : pl (.bv 0 : ITm Empty Φ 2) (flatTm (((g.block j).bsubst fun _ => (.inr (.bv 0) :
      LetCase.LocallyNameless.Tm Empty Φ 1)).expand j τ jL jR)) =
      flatTm ((((g.block j).bsubst fun _ => (.inr (.bv 0) : LetCase.LocallyNameless.Tm Empty Φ 1)).expand j τ jL jR).bsubst
        fun _ => .bv 0) := flatTm_bsubst' (fun _ => (.bv 0 : LetCase.LocallyNameless.Tm Empty Φ 2)) _
  rw [e₁, e₂, expand_bsubst, expand_bsubst, Flat.bsubst_comp']
  rfl

include hτ hj in
/-- **The state map after a block is the expanded block.** -/
theorem expand_post :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
      Equiv pe Γ₀ γ (.let₁ (flatTm f) (pl (.bv 0) (xPost (Φ := Φ) j τ jL jR)))
        (flatTm (f.expand j τ jL jR)) (flatTy R₂ D) := by
  intro m γ f w
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (flatTy R D))
      (pl (.bv 0) (xPost (Φ := Φ) j τ jL jR)) (flatTy R₂ D) :=
    pl_hasType .bv (xPost_hasType j τ jL jR hτ hj)
  induction w with
  | @br k δ i a =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append R D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have hX := flatTm_hasType' (Body.br (L := append R D) (γ := δ) i a)
    have hl : HasType Φ Γ₀ (δ.snoc PB) (.inl (.bv 0) : ITm Empty Φ (k + 1)) (flatTy R₂ D) := .inl .bv
    have hT : HasType Φ Γ₀ (δ.snoc S) (caseTree n (xBranch (Φ := Φ) j τ jL jR)) S₂ :=
      caseTree_hasType n R _ (xBranch_hasType j τ jL jR hτ hj)
    have hr : HasType Φ Γ₀ (δ.snoc S) (.inr (caseTree n (xBranch (Φ := Φ) j τ jL jR))) (flatTy R₂ D) := .inr hT
    have eB := Equiv.bindCase (pureEff := pe) hX hl hr
    have hu : ITm.underBinder (.inr (caseTree n (xBranch (Φ := Φ) j τ jL jR)) : ITm Empty Φ (k + 1)) =
        .inr (caseTree n (xBranch (Φ := Φ) j τ jL jR)) :=
      congrArg ITm.inr (underBinder_caseTree n _)
    have hi : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (k + 1)) = .inl (.bv 0) := rfl
    rw [hu, hi] at eB
    rw [pl_xPost]
    by_cases h : i.val < n
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have ha' : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R ⟨i.val, h⟩) := by
        have e : append R D i = R ⟨i.val, h⟩ := SSA.FiniteSum.append_left R D ⟨i.val, h⟩
        rw [← e]
        exact ha
      have hjx := inj_hasType n R ⟨i.val, h⟩ ha'
      rw [hroute] at eB ⊢
      have e₁ := Equiv.caseBetaR (pureEff := pe) hjx hl hr
      have e₂ := let_inr_comm (pe := pe) (A := PB) hjx hT
      have e₃ := let_inj_caseTree (pe := pe) n R (xBranch j τ jL jR) (xBranch_hasType j τ jL jR hτ hj)
        ⟨i.val, h⟩ ha'
      by_cases hc : i.val = j.val
      · have hij : (⟨i.val, h⟩ : Fin n) = j := Fin.ext hc
        have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).expand j τ jL jR) =
            .let₁ (Morphism.CaseIter.embed a.1) (.case (.bv 0) (.inr (Positional.Iter.inj jL.val (.bv 0)))
              (.inr (Positional.Iter.inj jR.val (.bv 0)))) := by
          simp [Flat.expand, dispatchLR, flatTm, routeTm, hc, Morphism.CaseIter.embed]
        rw [hcol]
        simp only [xBranch, hij, ↓reduceIte] at e₃
        rw [pl_disp] at e₃
        have ha'' : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (Silmaril.coprod (R₂ jL) (R₂ jR)) := by
          rw [← hj, ← hij]; exact ha'
        have hP : HasType Φ Γ₀ ((δ.snoc (R ⟨i.val, h⟩)).snoc (R₂ jL)) (Positional.Iter.inj jL.val (.bv 0)) S₂ :=
          inj_hasType n₂ R₂ jL .bv
        have hQ : HasType Φ Γ₀ ((δ.snoc (R ⟨i.val, h⟩)).snoc (R₂ jR)) (Positional.Iter.inj jR.val (.bv 0)) S₂ :=
          inj_hasType n₂ R₂ jR .bv
        have hsel : HasType Φ Γ₀ (δ.snoc (R ⟨i.val, h⟩)) (.bv 0) (Silmaril.coprod (R₂ jL) (R₂ jR)) := by
          have et : R ⟨i.val, h⟩ = Silmaril.coprod (R₂ jL) (R₂ jR) := by rw [hij, hj]
          exact (congrArg (HasType Φ Γ₀ (δ.snoc (R ⟨i.val, h⟩)) (.bv 0)) et).mp .bv
        have hcase := HasType.case hsel hP hQ
        have e₄ := let_inr_comm (pe := pe) (A := PB) ha' hcase
        have e₅ := inr_case (pe := pe) (T' := PB) hsel hP hQ
        exact eB.symm.trans (e₁.trans (e₂.trans ((Equiv.inr e₃).trans (e₄.symm.trans
          (Equiv.let₁ (.refl ha') e₅.symm)))))
      · have hjk : (⟨i.val, h⟩ : Fin n) ≠ j := fun e => hc (congrArg Fin.val e)
        have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).expand j τ jL jR) =
            .inr (Positional.Iter.inj (τ ⟨i.val, h⟩).val (Morphism.CaseIter.embed a.1)) := by
          simp [Flat.expand, flatTm, routeTm, h, hc]
        rw [hcol]
        simp only [xBranch, hjk, ↓reduceIte] at e₃
        rw [pl_inj_bv] at e₃
        have e₄ := let_inj (pe := pe) ha' n₂ R₂ (τ ⟨i.val, h⟩) (hτ _ hjk)
        exact eB.symm.trans (e₁.trans (e₂.trans (.inr (e₃.trans e₄))))
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).expand j τ jL jR) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [Flat.expand, flatTm, routeTm, h]
      rw [hroute] at eB hX ⊢
      rw [hcol]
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

section Main

variable {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}

include hτ hj in
/-- The uniformity square of the expansion state map, at any context. -/
theorem expand_square (w : Witness g BoundCtx.nil R D)
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (hblock : ∀ k, k ≠ j → g₂.block (τ k) = (g.block k).expand j τ jL jR)
    (hL : g₂.block jL = ((g.block j).bsubst fun _ => .inl (.bv 0)).expand j τ jL jR)
    (hR : g₂.block jR = ((g.block j).bsubst fun _ => .inr (.bv 0)).expand j τ jL jR)
    {m : Nat} {β : BoundCtx (Ty α) m} :
    Equiv pe Γ₀ (β.snoc S)
      (.case (caseTree (m := m) n fun k => flatTm (g.block k)) (.inl (.bv 0))
        (.inr (ITm.underBinder (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR)))))
      (ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR))) (flatTy R₂ D) := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hb := caseTree_hasType (β := β) n R _ hB
  have hb₂₀ := caseTree_hasType (β := BoundCtx.nil) (m := 0) n₂ R₂ _ hB₂
  have hBh := xBranch_hasType (Φ := Φ) j τ jL jR hτ hj
  have hh : HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR)) S₂ :=
    caseTree_hasType n R _ hBh
  have hp : Pure pe (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR)) :=
    caseTree_pure n _ (xBranch_pure j τ jL jR)
  have hl : HasType Φ Γ₀ ((β.snoc S).snoc PB) (.inl (.bv 0) : ITm Empty Φ (m + 2)) (flatTy R₂ D) := .inl .bv
  have hr : HasType Φ Γ₀ ((β.snoc S).snoc S)
      (.inr (ITm.underBinder (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR))))
      (flatTy R₂ D) := .inr hh.underBinder
  have eL₁ := Equiv.bindCase (pureEff := pe) hb hl hr
  have hpost : (ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (m + 2)))
      (ITm.underBinder (.inr (ITm.underBinder
        (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR))))) :
        ITm Empty Φ (m + 2)) = pl (.bv 0) (xPost (Φ := Φ) j τ jL jR) := by
    rw [pl_xPost j τ jL jR]
    show ITm.case _ _ (.inr (ITm.underBinder (ITm.underBinder (caseTree n _)))) = _
    rw [underBinder_caseTree, underBinder_caseTree]
    rfl
  rw [hpost] at eL₁
  have eL₂ := let_caseTree (pe := pe) (xPost_hasType j τ jL jR hτ hj) n R _ hB (β := β)
  have eL₃ := caseTree_congr (pe := pe) (β := β) n R _ _
    (fun k => expand_post (pe := pe) j τ jL jR hτ hj (w.block k))
  have hub : ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) =
      pl (.bv 0 : ITm Empty Φ (m + 2)) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)) := by
    rw [underBinder_caseTree, pl_caseTree]
  have eR₁ := Equiv.letBeta (pureEff := pe) hp hh (pl_hasType (.bv (ι := 0)) hb₂₀)
  have hinst : ITm.instantiate (pl (.bv 0 : ITm Empty Φ (m + 2))
      (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)))
      (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR)) =
      ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR)) := by rw [hub]
  rw [hinst] at eR₁
  have eR₂ := let_caseTree (pe := pe) hb₂₀ n R _ hBh (β := β)
  have eR₃ := caseTree_congr (pe := pe) (β := β) (T := flatTy R₂ D) n R
    (fun k => .let₁ (xBranch (Φ := Φ) j τ jL jR k) (pl (.bv 0) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k))))
    (fun k => flatTm ((g.block k).expand j τ jL jR)) (fun k => by
      by_cases hk : k = j
      · rw [hk]
        simp only [xBranch, ↓reduceIte]
        have hsel : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (.bv 0)
            (Silmaril.coprod (R₂ jL) (R₂ jR)) :=
          (congrArg (HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (.bv 0)) hj).mp .bv
        have hd : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)).snoc S₂)
            (pl (.bv 0) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k))) (flatTy R₂ D) :=
          pl_hasType .bv hb₂₀
        have hP : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)).snoc (R₂ jL))
            (Positional.Iter.inj jL.val (.bv 0)) S₂ := inj_hasType n₂ R₂ jL .bv
        have hQ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)).snoc (R₂ jR))
            (Positional.Iter.inj jR.val (.bv 0)) S₂ := inj_hasType n₂ R₂ jR .bv
        have e₁ := Equiv.bindLetCase (pureEff := pe) hsel hP hQ hd
        simp only [pl_caseTree, underBinder_caseTree] at e₁
        have side : ∀ (t : Fin n₂), Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)).snoc (R₂ t))
            (.let₁ (Positional.Iter.inj t.val (.bv 0)) (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k)))
            (pl (.bv 0) (flatTm (g₂.block t))) (flatTy R₂ D) := fun t => by
          have c₁ := let_inj_caseTree (pe := pe) n₂ R₂ _ hB₂ t
            (β := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)).snoc (R₂ t)) (v := .bv 0) .bv
          have hbk : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)).snoc (R₂ t)).snoc (R₂ t))
              (pl (.bv 0) (flatTm (g₂.block t))) (flatTy R₂ D) := pl_hasType .bv (hB₂ t)
          have c₂ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 2)) (.bv (ι := 0)) hbk
          rw [show ITm.instantiate (pl (.bv 0 : ITm Empty Φ 3) (flatTm (g₂.block t))) (.bv 0) =
            pl (.bv 0 : ITm Empty Φ 2) (flatTm (g₂.block t)) by simp only [ITm.instantiate, bsubst_pl]; rfl] at c₂
          exact c₁.trans c₂
        have hT := (expand_post (pe := pe) j τ jL jR hτ hj (w.block j)).hasType.2
        have hT' : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R₂ jL) (R₂ jR)))
            (flatTm ((g.block j).expand j τ jL jR)) (flatTy R₂ D) := by rw [← hj]; exact hT
        have eη := coprod_eta (pe := pe) hT'
        rw [← hj] at eη
        rw [plL_eq j τ jL jR hL, plR_eq j τ jL jR hR] at eη
        rw [pl_caseTree]
        exact e₁.trans ((Equiv.case (.refl hsel) (side jL) (side jR)).trans eη.symm)
      · simp only [xBranch, hk, ↓reduceIte]
        have e₁ := let_inj_caseTree (pe := pe) n₂ R₂ _ hB₂ (τ k)
          (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (v := .bv 0) (by rw [hτ k hk]; exact .bv)
        rw [← pl_caseTree (m := 1)] at e₁
        have hbk : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc (R k))
            (pl (.bv 0) (flatTm (g₂.block (τ k)))) (flatTy R₂ D) := by
          have hk' := hB₂ (τ k)
          rw [hτ k hk] at hk'
          exact pl_hasType .bv hk'
        have e₂ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0)) hbk
        have hi₂ : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (flatTm (g₂.block (τ k)))) (.bv 0) =
            flatTm ((g.block k).expand j τ jL jR) := by
          simp only [ITm.instantiate, bsubst_pl]
          rw [show (ITm.bsubst (Fin.cases (.bv 0) fun i => .bv i) (.bv 0 : ITm Empty Φ 2) : ITm Empty Φ 1) = .bv 0 from rfl,
            LetIter.LocallyNameless.Regroup.pl_bv_zero, hblock k hk]
        rw [hi₂] at e₂
        exact e₁.trans e₂)
  exact eL₁.trans (eL₂.trans (eL₃.trans (eR₃.symm.trans (eR₂.symm.trans eR₁))))

include hτ hj in
/-- **State expansion is a derivable equivalence.**
Row `j`, of type `B + C`, splits into rows `jL : B` and `jR : C`; other
rows are relabeled by `τ`. Uniformity runs along the pure state map that
cases on row `j`'s payload. -/
theorem expand_equiv (w : Witness g BoundCtx.nil R D)
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (hblock : ∀ k, k ≠ j → g₂.block (τ k) = (g.block k).expand j τ jL jR)
    (hL : g₂.block jL = ((g.block j).bsubst fun _ => .inl (.bv 0)).expand j τ jL jR)
    (hR : g₂.block jR = ((g.block j).bsubst fun _ => .inr (.bv 0)).expand j τ jL jR)
    (hentry : g₂.entry = g.entry.expand j τ jL jR) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm g₂ R₂) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hF := flatTm_hasType' w.entry
  have hBh := xBranch_hasType (Φ := Φ) j τ jL jR hτ hj
  have hH : ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n (xBranch (Φ := Φ) j τ jL jR)) S₂ :=
    caseTree_hasType n R _ hBh
  have hC₂ : ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc S₂) (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) (flatTy R₂ D) :=
    caseTree_hasType n₂ R₂ _ hB₂
  -- the small side
  have U := Equiv.uniformity (pureEff := pe) (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S)
    (.bv (ι := 0)) hH (caseTree_pure n _ (xBranch_pure j τ jL jR)) (caseTree_hasType n R _ hB) hC₂
    (expand_square (pe := pe) j τ jL jR hτ hj w w₂ hblock hL hR (m := 1))
  have eβ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0))
    (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S))
  rw [show ITm.instantiate (caseTree (m := 1) n (xBranch (Φ := Φ) j τ jL jR))
      (.bv 0) = caseTree (m := 0) n (xBranch (Φ := Φ) j τ jL jR) from
      bsubst_caseTree n _ _ rfl] at eβ
  have eS : Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.case (flatTm g.entry) (.bv 0) (.iter (caseTree (m := 0) n (xBranch (Φ := Φ) j τ jL jR))
        (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)))) PB := by
    rw [graphTm_loopK]
    exact .case (.refl hF) (.refl .bv) (U.trans (.iter eβ (.refl hC₂)))
  have eB := Equiv.bindCase (pureEff := pe) hF (.bv (ι := 0)) (.iter hH hC₂)
  have hu : ITm.underBinder (.iter (caseTree (m := 0) n (xBranch (Φ := Φ) j τ jL jR))
      (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)) : ITm Empty Φ 1) =
      .iter (caseTree (m := 1) n (xBranch (Φ := Φ) j τ jL jR))
        (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k)) := by
    simp only [ITm.underBinder, ITm.rename]
    rw [rename_caseTree n _ _ rfl, rename_caseTree n₂ _ _ rfl]
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ 1) = .bv 0 from rfl, hu] at eB
  -- the big side
  have eE := expand_post (pe := pe) j τ jL jR hτ hj w.entry
  rw [← hentry] at eE
  have e₁ : Equiv pe Γ₀ BoundCtx.nil (graphTm g₂ R₂)
      (.case (.let₁ (flatTm g.entry) (pl (.bv 0) (xPost (Φ := Φ) j τ jL jR))) (.bv 0)
        (loopK (fun k => flatTm (g₂.block k)) 0)) PB := by
    rw [graphTm_loopK]
    exact .case eE.symm (.refl .bv) (.refl (loopK_hasType _ hB₂))
  have e₂ := case_let_loop (pe := pe) _ hB₂ hF (pl_hasType
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (xPost_hasType (D := D) j τ jL jR hτ hj))
  rw [pl_xPost j τ jL jR] at e₂ e₁
  have e₃ := case_case_loop (pe := pe) _ hB₂ (A := PB) (A' := S)
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)).snoc PB)
      (.inl (.bv 0)) (flatTy R₂ D))
    (.inr (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D))))
  have e₄ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc PB)
      (.case (.inl (.bv 0)) (.bv 0) (loopK (fun k => flatTm (g₂.block k)) 2)) (.bv 0) PB :=
    (Equiv.caseBetaL (.bv (ι := 0)) .bv (loopK_hasType _ hB₂)).trans (Equiv.letEta .bv)
  have e₅ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc S)
      (.case (.inr (caseTree (m := 1) n (xBranch (Φ := Φ) j τ jL jR))) (.bv 0)
        (loopK (fun k => flatTm (g₂.block k)) 2))
      (.iter (caseTree (m := 1) n (xBranch (Φ := Φ) j τ jL jR))
        (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k))) PB := by
    have c₁ := Equiv.caseBetaR (pureEff := pe) (A := PB) hH
      (.bv (ι := 0) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)).snoc S).snoc PB)
        (.bv 0) PB) (loopK_hasType _ hB₂)
    have c₂ := Equiv.iterBind (pureEff := pe) (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)))
      (hC₂ (m := 2))
    rw [underBinder_caseTree] at c₂
    unfold loopK at c₁
    exact c₁.trans c₂.symm
  exact eS.trans (eB.trans ((Equiv.let₁ (.refl hF) (Equiv.case (.refl .bv) e₄ e₅).symm).trans
    ((Equiv.let₁ (.refl hF) e₃.symm).trans (e₂.symm.trans e₁.symm))))

end Main

end Expand

section Congr

variable {n exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α}

/-- **Block congruence**: graphs with the same entry and natively equivalent
blocks compile to equivalent terms. -/
theorem graphTm_block_congr {g g' : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D)
    (he : g.entry = g'.entry)
    (hb : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (flatTm (g.block k)) (flatTm (g'.block k))
      (flatTy R D)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm g' R) (packedExitType (List.ofFn D)) := by
  rw [graphTm_loopK, graphTm_loopK, ← he]
  have hB := fun k => flatTm_hasType' (w.block k)
  exact .case (.refl (flatTm_hasType' w.entry)) (.refl .bv)
    (.iter (.refl .bv) (caseTree_congr n R _ _ hb))

end Congr

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
