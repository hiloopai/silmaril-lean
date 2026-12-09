module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand

/-! # Proofs: uniformity along a pure state map, row by row

`graph_uniform` abstracts the plumbing of #8186's state expansion. A pure
typed state map is given branch by branch (`H k` reads row `k`'s payload and
injects into the new packed state). If every row satisfies its square, and
the entry satisfies the entry square, the compiled graphs are LetIter
`Equiv`. -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

variable {n n₂ exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} {R₂ : Fin n₂ → Ty α}
  (H : Fin n → ITm Empty Φ 1)

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "S₂" => packedExitType (List.ofFn R₂)

/-- Post-composition of a block's result with the state map. -/
def uPost : ITm Empty Φ 1 := .case (.bv 0) (.inl (.bv 0)) (.inr (pl (.bv 0) (caseTree (m := 0) n H)))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_uPost {k : Nat} :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (uPost H) = .case (.bv 0) (.inl (.bv 0)) (.inr (caseTree n H)) := by
  have h : ITm.bsubst (ITm.upSub fun _ : Fin 1 => (.bv 0 : ITm Empty Φ (k + 1)))
      (pl (.bv 0 : ITm Empty Φ 2) (caseTree (m := 0) n H)) = caseTree n H := by
    rw [bsubst_pl]
    exact pl_caseTree n _
  show ITm.case _ _ (.inr (ITm.bsubst _ _)) = _
  rw [h]
  rfl

variable {H} (hH : ∀ k, HasType Φ (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (H k)
  (packedExitType (List.ofFn R₂)))

include hH in
omit [HasEff Φ ε] in
theorem uPost_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod PB S)) (uPost H)
      (Silmaril.coprod PB S₂) :=
  .case .bv (.inl .bv) (.inr (pl_hasType .bv (caseTree_hasType n R _ hH)))

variable (hHp : ∀ k, Pure pe (H k)) {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}

include hH hHp in
/-- The uniformity square, from the row squares. -/
theorem uniform_square (w : Witness g BoundCtx.nil R D) (w₂ : Witness g₂ BoundCtx.nil R₂ D)
    (hrow : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.let₁ (flatTm (g.block k)) (pl (.bv 0) (uPost H)))
      (.let₁ (H k) (pl (.bv 0) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)))) (flatTy R₂ D))
    {m : Nat} {β : BoundCtx (Ty α) m} :
    Equiv pe Γ₀ (β.snoc S)
      (.case (caseTree (m := m) n fun k => flatTm (g.block k)) (.inl (.bv 0))
        (.inr (ITm.underBinder (caseTree (m := m) n H))))
      (ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n H)) (flatTy R₂ D) := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hb := caseTree_hasType (β := β) n R _ hB
  have hb₂₀ := caseTree_hasType (β := BoundCtx.nil) (m := 0) n₂ R₂ _ hB₂
  have hh : HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n H) S₂ := caseTree_hasType n R _ hH
  have hp : Pure pe (caseTree (m := m) n H) := caseTree_pure n _ hHp
  have hl : HasType Φ Γ₀ ((β.snoc S).snoc PB) (.inl (.bv 0) : ITm Empty Φ (m + 2)) (flatTy R₂ D) := .inl .bv
  have hr : HasType Φ Γ₀ ((β.snoc S).snoc S) (.inr (ITm.underBinder (caseTree (m := m) n H))) (flatTy R₂ D) :=
    .inr hh.underBinder
  have eL₁ := Equiv.bindCase (pureEff := pe) hb hl hr
  have hpost : (ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (m + 2)))
      (ITm.underBinder (.inr (ITm.underBinder (caseTree (m := m) n H)))) : ITm Empty Φ (m + 2)) =
        pl (.bv 0) (uPost H) := by
    rw [pl_uPost H]
    show ITm.case _ _ (.inr (ITm.underBinder (ITm.underBinder (caseTree n _)))) = _
    rw [underBinder_caseTree, underBinder_caseTree]
    rfl
  rw [hpost] at eL₁
  have eL₂ := let_caseTree (pe := pe) (uPost_hasType (D := D) hH) n R _ hB (β := β)
  have eM := caseTree_congr (pe := pe) (β := β) n R _ _ hrow
  have hub : ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) =
      pl (.bv 0 : ITm Empty Φ (m + 2)) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)) := by
    rw [underBinder_caseTree, pl_caseTree]
  have eR₁ := Equiv.letBeta (pureEff := pe) hp hh (pl_hasType (.bv (ι := 0)) hb₂₀)
  have hinst : ITm.instantiate (pl (.bv 0 : ITm Empty Φ (m + 2))
      (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k))) (caseTree (m := m) n H) =
      ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n H) := by rw [hub]
  rw [hinst] at eR₁
  have eR₂ := let_caseTree (pe := pe) hb₂₀ n R _ hH (β := β)
  exact eL₁.trans (eL₂.trans (eM.trans (eR₂.symm.trans eR₁)))

include hH hHp in
/-- **Uniformity along a pure state map, row by row.** -/
theorem graph_uniform (w : Witness g BoundCtx.nil R D) (w₂ : Witness g₂ BoundCtx.nil R₂ D)
    (hrow : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.let₁ (flatTm (g.block k)) (pl (.bv 0) (uPost H)))
      (.let₁ (H k) (pl (.bv 0) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)))) (flatTy R₂ D))
    (hentry : Equiv pe Γ₀ BoundCtx.nil (.let₁ (flatTm g.entry) (pl (.bv 0) (uPost H))) (flatTm g₂.entry)
      (flatTy R₂ D)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm g₂ R₂) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hF := flatTm_hasType' w.entry
  have hHt : ∀ {m : Nat} {β : BoundCtx (Ty α) m}, HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n H) S₂ :=
    caseTree_hasType n R _ hH
  have hC₂ : ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc S₂) (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) (flatTy R₂ D) :=
    caseTree_hasType n₂ R₂ _ hB₂
  have U := Equiv.uniformity (pureEff := pe) (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S)
    (.bv (ι := 0)) hHt (caseTree_pure n _ hHp) (caseTree_hasType n R _ hB) hC₂
    (uniform_square hH hHp w w₂ hrow (m := 1))
  have eβ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0))
    (hHt (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S))
  rw [show ITm.instantiate (caseTree (m := 1) n H) (.bv 0) = caseTree (m := 0) n H from
      bsubst_caseTree n _ _ rfl] at eβ
  have eS : Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.case (flatTm g.entry) (.bv 0) (.iter (caseTree (m := 0) n H)
        (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)))) PB := by
    rw [graphTm_loopK]
    exact .case (.refl hF) (.refl .bv) (U.trans (.iter eβ (.refl hC₂)))
  have eB := Equiv.bindCase (pureEff := pe) hF (.bv (ι := 0)) (.iter hHt hC₂)
  have hu : ITm.underBinder (.iter (caseTree (m := 0) n H)
      (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)) : ITm Empty Φ 1) =
      .iter (caseTree (m := 1) n H) (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k)) := by
    simp only [ITm.underBinder, ITm.rename]
    rw [rename_caseTree n _ _ rfl, rename_caseTree n₂ _ _ rfl]
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ 1) = .bv 0 from rfl, hu] at eB
  have e₁ : Equiv pe Γ₀ BoundCtx.nil (graphTm g₂ R₂)
      (.case (.let₁ (flatTm g.entry) (pl (.bv 0) (uPost H))) (.bv 0)
        (loopK (fun k => flatTm (g₂.block k)) 0)) PB := by
    rw [graphTm_loopK]
    exact .case hentry.symm (.refl .bv) (.refl (loopK_hasType _ hB₂))
  have e₂ := case_let_loop (pe := pe) _ hB₂ hF (pl_hasType
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (uPost_hasType (D := D) hH))
  rw [pl_uPost H] at e₂ e₁
  have e₃ := case_case_loop (pe := pe) _ hB₂ (A := PB) (A' := S)
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)).snoc PB)
      (.inl (.bv 0)) (flatTy R₂ D))
    (.inr (hHt (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D))))
  have e₄ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc PB)
      (.case (.inl (.bv 0)) (.bv 0) (loopK (fun k => flatTm (g₂.block k)) 2)) (.bv 0) PB :=
    (Equiv.caseBetaL (.bv (ι := 0)) .bv (loopK_hasType _ hB₂)).trans (Equiv.letEta .bv)
  have e₅ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc S)
      (.case (.inr (caseTree (m := 1) n H)) (.bv 0) (loopK (fun k => flatTm (g₂.block k)) 2))
      (.iter (caseTree (m := 1) n H) (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k))) PB := by
    have c₁ := Equiv.caseBetaR (pureEff := pe) (A := PB) hHt
      (.bv (ι := 0) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)).snoc S).snoc PB)
        (.bv 0) PB) (loopK_hasType _ hB₂)
    have c₂ := Equiv.iterBind (pureEff := pe) (hHt (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)))
      (hC₂ (m := 2))
    rw [underBinder_caseTree] at c₂
    unfold loopK at c₁
    exact c₁.trans c₂.symm
  exact eS.trans (eB.trans ((Equiv.let₁ (.refl hF) (Equiv.case (.refl .bv) e₄ e₅).symm).trans
    ((Equiv.let₁ (.refl hF) e₃.symm).trans (e₂.symm.trans e₁.symm))))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
