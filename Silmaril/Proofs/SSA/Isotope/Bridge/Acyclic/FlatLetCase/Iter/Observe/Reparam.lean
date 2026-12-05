module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Uniform

/-! # Proofs: reparameterizing every row along a retraction -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ

omit [HasTy Φ (Ty α)] in
theorem inj_pure' {m : Nat} {v : ITm Empty Φ m} (hv : Pure pe v) :
    ∀ (k : Nat), Pure pe (Positional.Iter.inj k v)
  | 0 => .inl hv
  | k + 1 => .inr (inj_pure' hv k)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem embed_atTop {m : Nat} (t : LTm 1) :
    Morphism.CaseIter.embed (atTop (m := m) t) = pl (.bv 0) (Morphism.CaseIter.embed t) := by
  simp only [atTop, Morphism.CaseIter.embed_bsubst, pl]
  rfl

variable {n exits : Nat} {D : Fin exits → Ty α} {R R₂ : Fin n → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "S₂" => packedExitType (List.ofFn R₂)

/-- The state map at row `k`: encode, then inject. -/
def encBranch (enc : Fin n → LTm 1) (k : Fin n) : ITm Empty Φ 1 :=
  Positional.Iter.inj k.val (Morphism.CaseIter.embed (enc k))

variable (enc dec : Fin n → LetCase.LocallyNameless.Tm Empty Φ 1)
  (encD : ∀ k, LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
    ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))

include encD in
omit [HasEff Φ ε] in
theorem encBranch_hasType (k : Fin n) :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (encBranch enc k) S₂ :=
  inj_hasType n R₂ k (Morphism.CaseIter.embed_hasType (encD k).toHasType)

include encD in
/-- **The state map after a block is the reparameterized block.** -/
theorem reparam_post :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
      Equiv pe Γ₀ γ (.let₁ (flatTm f) (pl (.bv 0) (uPost (encBranch enc))))
        (flatTm (f.reparam enc)) (flatTy R₂ D) := by
  intro m γ f w
  have hH := encBranch_hasType (R₂ := R₂) enc encD
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (flatTy R D))
      (pl (.bv 0) (uPost (encBranch enc))) (flatTy R₂ D) :=
    pl_hasType .bv (uPost_hasType hH)
  induction w with
  | @br k δ i a =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append R D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have hX := flatTm_hasType' (Body.br (L := append R D) (γ := δ) i a)
    have hl : HasType Φ Γ₀ (δ.snoc PB) (.inl (.bv 0) : ITm Empty Φ (k + 1)) (flatTy R₂ D) := .inl .bv
    have hT : HasType Φ Γ₀ (δ.snoc S) (caseTree n (encBranch enc)) S₂ := caseTree_hasType n R _ hH
    have hr : HasType Φ Γ₀ (δ.snoc S) (.inr (caseTree n (encBranch enc))) (flatTy R₂ D) := .inr hT
    have eB := Equiv.bindCase (pureEff := pe) hX hl hr
    have hu : ITm.underBinder (.inr (caseTree n (encBranch enc)) : ITm Empty Φ (k + 1)) =
        .inr (caseTree n (encBranch enc)) :=
      congrArg ITm.inr (underBinder_caseTree n _)
    have hi : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (k + 1)) = .inl (.bv 0) := rfl
    rw [hu, hi] at eB
    rw [pl_uPost]
    by_cases h : i.val < n
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have ha' : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R ⟨i.val, h⟩) := by
        rw [← append_lt (R := R) (D := D) i h]
        exact ha
      have hjx := inj_hasType n R ⟨i.val, h⟩ ha'
      rw [hroute] at eB ⊢
      have e₁ := Equiv.caseBetaR (pureEff := pe) hjx hl hr
      have e₂ := let_inr_comm (pe := pe) (A := PB) hjx hT
      have e₃ := let_inj_caseTree (pe := pe) n R (encBranch enc) hH ⟨i.val, h⟩ ha'
      have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).reparam enc) =
          .let₁ (Morphism.CaseIter.embed a.1)
            (.inr (Positional.Iter.inj i.val (pl (.bv 0) (Morphism.CaseIter.embed (enc ⟨i.val, h⟩))))) := by
        rw [reparam_br_lt enc i a.1 h]
        simp [flatTm, routeTm, h, embed_atTop]
      rw [hcol]
      have hpl : pl (.bv 0 : ITm Empty Φ (k + 1)) (encBranch enc ⟨i.val, h⟩) =
          Positional.Iter.inj i.val (pl (.bv 0) (Morphism.CaseIter.embed (enc ⟨i.val, h⟩))) := by
        simp only [encBranch, pl]
        rw [bsubst_inj]
      rw [hpl] at e₃
      have hJ : HasType Φ Γ₀ (δ.snoc (R ⟨i.val, h⟩))
          (Positional.Iter.inj i.val (pl (.bv 0) (Morphism.CaseIter.embed (enc ⟨i.val, h⟩)))) S₂ :=
        inj_hasType n R₂ ⟨i.val, h⟩ (pl_hasType .bv (Morphism.CaseIter.embed_hasType (encD _).toHasType))
      have e₄ := let_inr_comm (pe := pe) (A := PB) ha' hJ
      exact eB.symm.trans (e₁.trans (e₂.trans ((Equiv.inr e₃).trans e₄.symm)))
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).reparam enc) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        rw [reparam_br_ge enc i a.1 h]
        simp [flatTm, routeTm, h]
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

variable (decD : ∀ k, LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
    ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
  (hret : ∀ k, Equiv pe (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
    (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
  {g : FiniteCFG Φ n exits 0}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem flatTm_reparam_block (k : Fin n) :
    flatTm ((g.reparam enc dec).block k) =
      .let₁ (Morphism.CaseIter.embed (dec k)) (pl (.bv 0) (flatTm ((g.block k).reparam enc))) := by
  show flatTm (.let₁ _ _) = _
  simp only [flatTm]
  rw [← flatTm_bsubst']
  rfl

include encD decD hret in
/-- **The row square**: encoding, decoding and running the block is running
the block. -/
theorem reparam_row (w : Witness g BoundCtx.nil R D) (k : Fin n) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.let₁ (flatTm (g.block k)) (pl (.bv 0) (uPost (encBranch enc))))
      (.let₁ (encBranch enc k) (pl (.bv 0) (caseTree (m := 0) n fun k => flatTm ((g.reparam enc dec).block k))))
      (flatTy R₂ D) := by
  have eP := reparam_post (pe := pe) enc encD (w.block k)
  have hB₂ := fun k => flatTm_hasType' ((w.reparam enc dec encD decD).block k)
  have hv : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (Morphism.CaseIter.embed (enc k)) (R₂ k) :=
    Morphism.CaseIter.embed_hasType (encD k).toHasType
  have e₁ := let_inj_caseTree (pe := pe) n R₂ (fun k => flatTm ((g.reparam enc dec).block k)) hB₂ k
    (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) hv
  rw [flatTm_reparam_block, pl_let_pl] at e₁
  rw [pl_caseTree]
  have hB : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (flatTm ((g.block k).reparam enc))
      (flatTy R₂ D) := flatTm_hasType' ((w.block k).reparam enc encD)
  have hb : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc (R₂ k))
      (pl (.bv 0) (Morphism.CaseIter.embed (dec k))) (R k) :=
    pl_hasType .bv (Morphism.CaseIter.embed_hasType (decD k).toHasType)
  have hc : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc (R k))
      (pl (.bv 0) (flatTm ((g.block k).reparam enc))) (flatTy R₂ D) := pl_hasType .bv hB
  have eA := Equiv.bindLet (pureEff := pe) hv hb hc
  rw [underBinder_pl] at eA
  have hr := hret k
  rw [show Morphism.CaseIter.embed (LetCase.LocallyNameless.Tm.let₁ (enc k) (atTop (dec k))) =
      .let₁ (Morphism.CaseIter.embed (enc k)) (pl (.bv 0) (Morphism.CaseIter.embed (dec k))) by
    rw [← embed_atTop]; rfl] at hr
  have eR : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.let₁ (.let₁ (Morphism.CaseIter.embed (enc k)) (pl (.bv 0) (Morphism.CaseIter.embed (dec k))))
        (pl (.bv 0) (flatTm ((g.block k).reparam enc))))
      (.let₁ (.bv 0) (pl (.bv 0) (flatTm ((g.block k).reparam enc)))) (flatTy R₂ D) :=
    .let₁ hr (.refl hc)
  have eβ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0)) hc
  rw [show ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (flatTm ((g.block k).reparam enc))) (.bv 0) =
      flatTm ((g.block k).reparam enc) by
    simp only [ITm.instantiate, bsubst_pl]
    exact LetIter.LocallyNameless.Regroup.pl_bv_zero _] at eβ
  exact eP.trans ((e₁.trans (eA.symm.trans (eR.trans eβ))).symm)

include encD decD hret in
/-- **Reparameterizing every row along a retraction is a derivable
equivalence.** -/
theorem reparam_equiv (w : Witness g BoundCtx.nil R D) (hencF : ∀ k, opFree (enc k) = true) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.reparam enc dec) R₂) PB :=
  graph_uniform (encBranch_hasType enc encD)
    (fun k => inj_pure' (pure_embed _ (hencF k)) k.val) w (w.reparam enc dec encD decD)
    (reparam_row enc dec encD decD hret w) (reparam_post enc encD w.entry)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
