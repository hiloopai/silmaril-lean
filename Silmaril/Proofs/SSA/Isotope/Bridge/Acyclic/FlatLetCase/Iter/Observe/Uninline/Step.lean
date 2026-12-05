module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline

/-! # Proofs: the un-inline step, by a regrouping of the packed state -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

/-- Distribute a binding over a case on the newest slot. -/
theorem let_case_dist {k : Nat} {β : BoundCtx (Ty α) k} {A B T T' : Ty α} {X Y K : ITm Empty Φ 1}
    (hX : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) X T) (hY : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) Y T) (hK : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) K T') :
    Equiv pe Γ₀ (β.snoc (Silmaril.coprod A B)) (.let₁ (.case (.bv 0) (pl (.bv 0) X) (pl (.bv 0) Y)) (pl (.bv 0) K))
      (.case (.bv 0) (pl (.bv 0) (.let₁ X (pl (.bv 0) K))) (pl (.bv 0) (.let₁ Y (pl (.bv 0) K)))) T' := by
  have hd : HasType Φ Γ₀ ((β.snoc (Silmaril.coprod A B)).snoc T) (pl (.bv 0) K) T' := pl_hasType .bv hK
  have e := Equiv.bindLetCase (pureEff := pe) (.bv (ι := 0)) (pl_hasType (.bv (ι := 0)) hX)
    (pl_hasType (.bv (ι := 0)) hY) hd
  rw [underBinder_pl] at e
  rw [pl_let_pl, pl_let_pl]
  exact e

section Regroup

variable {n : Nat} (R : Fin (n + 1) → Ty α) (R' : Fin (n + 1 + 1) → Ty α) (M : Ty α)
  (hR : ∀ i : Fin (n + 1), R' i.castSucc = R i) (hM : R' (Fin.last (n + 1)) = M)

local notation "S" => packedExitType (List.ofFn R)
local notation "S'" => packedExitType (List.ofFn R')
local notation "C" => tailTy R

/-- Rows `1, …, n` keep their place. -/
def hC : ITm Empty Φ 1 := caseTree n fun i => Positional.Iter.inj (i.val + 1) (.bv 0)

/-- `C + A`: rows `1, …, n`, then row `0`. -/
def hCA : ITm Empty Φ 1 := .case (.bv 0) (pl (.bv 0) (hC (Φ := Φ) (n := n))) (pl (.bv 0) (Positional.Iter.inj 0 (.bv 0)))

/-- **The regrouping** of the split state `(C + A) + M` into the reified graph's
packed rows: rows keep their index, and phase `1` becomes the fresh row. -/
def hX : ITm Empty Φ 1 :=
  .case (.bv 0) (pl (.bv 0) (hCA (Φ := Φ) (n := n))) (pl (.bv 0) (Positional.Iter.inj (n + 1) (.bv 0)))

include hR in
omit [HasEff Φ ε] in
theorem hC_hasType : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C) (hC (Φ := Φ) (n := n)) S' :=
  caseTree_hasType n (fun i => R i.succ) (fun i => Positional.Iter.inj (i.val + 1) (.bv 0)) fun i => inj_hasType (n + 1 + 1) R' ⟨i.val + 1, by omega⟩ (by
    rw [show (⟨i.val + 1, by omega⟩ : Fin (n + 1 + 1)) = i.succ.castSucc from Fin.ext rfl, hR]
    exact .bv)

include hR in
omit [HasEff Φ ε] in
theorem hCA_hasType : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod C (R 0))) (hCA (Φ := Φ) (n := n)) S' :=
  .case .bv (pl_hasType .bv (hC_hasType R R' hR))
    (pl_hasType .bv (inj_hasType (n + 1 + 1) R' 0 (by
      rw [show (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc from rfl, hR]
      exact .bv)))

include hR hM in
omit [HasEff Φ ε] in
theorem hX_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (Silmaril.coprod C (R 0)) M)) (hX (Φ := Φ) (n := n)) S' :=
  .case .bv (pl_hasType .bv (hCA_hasType R R' hR))
    (pl_hasType .bv (inj_hasType (n + 1 + 1) R' (Fin.last (n + 1)) (by rw [hM]; exact .bv)))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_hCA_swap :
    pl (swapI : ITm Empty Φ 1) (hCA (Φ := Φ) (n := n)) =
      .case swapI (pl (.bv 0) (hC (Φ := Φ) (n := n))) (pl (.bv 0) (Positional.Iter.inj 0 (.bv 0))) := by
  simp only [pl, hCA, ITm.bsubst]
  rw [← pl, ← pl, bsubst_pl, bsubst_pl]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inst_pl_bv {k : Nat} (X : ITm Empty Φ 1) :
    ITm.instantiate (pl (.bv 0 : ITm Empty Φ (k + 2)) X) (.bv 0) = pl (.bv 0) X := by
  unfold ITm.instantiate
  rw [bsubst_pl]
  rfl

include hR in
/-- **The swap followed by the regrouping is the inclusion of old rows.** -/
theorem swap_hCA :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R 0) C))
      (.let₁ swapI (pl (.bv 0) (hCA (Φ := Φ) (n := n)))) (injTm (Φ := Φ) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)))
      S' := by
  have hh := hCA_hasType (Φ := Φ) R R' hR
  have hc := hC_hasType (Φ := Φ) R R' hR
  have h0 : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) (Positional.Iter.inj 0 (.bv 0)) S' :=
    inj_hasType (n + 1 + 1) R' 0 (by
      rw [show (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc from rfl, hR]
      exact .bv)
  have hpl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R 0) C)).snoc
      (Silmaril.coprod C (R 0))) (pl (.bv 0) (hCA (Φ := Φ) (n := n))) S' := pl_hasType (.bv (ι := 0)) hh
  have e₁ := Equiv.letBeta (pureEff := pe) (.case .bv (.inr .bv) (.inl .bv)) swapI_hasType hpl
  have hi : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (hCA (Φ := Φ) (n := n))) swapI =
      pl swapI (hCA (Φ := Φ) (n := n)) := by
    unfold ITm.instantiate
    rw [bsubst_pl]
    rfl
  rw [hi, pl_hCA_swap] at e₁
  have hcB : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc C) (pl (.bv 0) (hC (Φ := Φ) (n := n))) S' :=
    pl_hasType .bv hc
  have h0B : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (R 0))
      (pl (.bv 0) (Positional.Iter.inj 0 (.bv 0) : ITm Empty Φ 1)) S' := pl_hasType .bv h0
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R 0) C)).snoc (R 0))
      (.inr (.bv 0)) (Silmaril.coprod C (R 0)) := .inr .bv
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R 0) C)).snoc C)
      (.inl (.bv 0)) (Silmaril.coprod C (R 0)) := .inl .bv
  have e₂ := case_case (pe := pe) (.bv (ι := 0)) hl hr hcB h0B
  rw [underBinder_pl, underBinder_pl] at e₂
  have hv₀ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R 0) C)).snoc (R 0))
      (.bv 0) (R 0) := .bv
  have hv₁ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R 0) C)).snoc C)
      (.bv 0) C := .bv
  have e₃ := LetIter.LocallyNameless.Regroup.case_inr (pe := pe) (A := C)
    (.bv : Pure pe (.bv (0 : Fin 2) : ITm Empty Φ 2)) hv₀ hcB h0B
  have e₄ := LetIter.LocallyNameless.Regroup.case_inl (pe := pe) (B := R 0)
    (.bv : Pure pe (.bv (0 : Fin 2) : ITm Empty Φ 2)) hv₁ hcB h0B
  rw [inst_pl_bv] at e₃ e₄
  have ht : injTm (Φ := Φ) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) =
      .case (.bv 0) (pl (.bv 0) (Positional.Iter.inj 0 (.bv 0))) (pl (.bv 0) (hC (Φ := Φ) (n := n))) := by
    simp only [injTm, caseTree, hC]
    rw [pl_caseTree]
    rfl
  rw [ht]
  exact e₁.trans (e₂.trans (.case (.refl .bv) e₃ e₄))

/-- Post-composition of the split body's result with the regrouping. -/
def Ph : ITm Empty Φ 1 := .case (.bv 0) (.inl (.bv 0)) (.inr (pl (.bv 0) (hX (Φ := Φ) (n := n))))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_Ph {m : Nat} (v : ITm Empty Φ m) :
    pl v (Ph (Φ := Φ) (n := n)) = .case v (.inl (.bv 0)) (.inr (pl (.bv 0) (hX (Φ := Φ) (n := n)))) := by
  simp only [pl, Ph, ITm.bsubst]
  rw [← pl, bsubst_pl]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_hX {m : Nat} (v : ITm Empty Φ m) :
    pl v (hX (Φ := Φ) (n := n)) = .case v (pl (.bv 0) (hCA (Φ := Φ) (n := n)))
      (pl (.bv 0) (Positional.Iter.inj (n + 1) (.bv 0))) := by
  simp only [pl, hX, ITm.bsubst]
  rw [← pl, ← pl, bsubst_pl, bsubst_pl]
  rfl

variable {B : Ty α}

local notation "X" => Silmaril.coprod (Silmaril.coprod C (R 0)) M

include hR hM in
omit [HasEff Φ ε] in
theorem Ph_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod B X)) (Ph (Φ := Φ) (n := n))
      (Silmaril.coprod B S') :=
  .case .bv (.inl .bv) (.inr (pl_hasType .bv (hX_hasType R R' M hR hM)))

include hR hM in
/-- **A wrapped phase continuing into `C + A`, post-composed with the
regrouping**: its continuation goes through `hCA`. -/
theorem wrapL_Ph {Y : Ty α} {t : ITm Empty Φ 1}
    (ht : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y) t (Silmaril.coprod B (Silmaril.coprod C (R 0)))) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y)
      (.let₁ (.case t (.inl (.bv 0)) (.inr (.inl (.bv 0)))) (pl (.bv 0) (Ph (Φ := Φ) (n := n))))
      (.case t (.inl (.bv 0)) (.inr (pl (.bv 0) (hCA (Φ := Φ) (n := n))))) (Silmaril.coprod B S') := by
  have hP := Ph_hasType (Φ := Φ) (B := B) R R' M hR hM
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (Silmaril.coprod B X))
      (pl (.bv 0) (Ph (Φ := Φ) (n := n))) (Silmaril.coprod B S') := pl_hasType .bv hP
  have hXd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc X)
      (pl (.bv 0) (hX (Φ := Φ) (n := n))) S' := pl_hasType .bv (hX_hasType R R' M hR hM)
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B) (.inl (.bv 0) : ITm Empty Φ 2)
      (Silmaril.coprod B X) := .inl .bv
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc (Silmaril.coprod C (R 0)))
      (.inr (.inl (.bv 0)) : ITm Empty Φ 2) (Silmaril.coprod B X) := .inr (.inl .bv)
  have e₁ := Equiv.bindLetCase (pureEff := pe) ht hl hr hd
  rw [underBinder_pl] at e₁
  -- the exit side
  have eL := Equiv.letBeta (pureEff := pe) (.inl .bv) hl hd
  have hiL : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 3) (Ph (Φ := Φ) (n := n))) (.inl (.bv 0)) =
      pl (.inl (.bv 0)) (Ph (Φ := Φ) (n := n)) := by
    unfold ITm.instantiate
    rw [bsubst_pl]
    rfl
  rw [hiL, pl_Ph (.inl (.bv 0) : ITm Empty Φ 2)] at eL
  have eL' := LetIter.LocallyNameless.Regroup.case_inl (pe := pe) (B := X)
    (.bv : Pure pe (.bv (0 : Fin 2) : ITm Empty Φ 2)) (.bv (ι := 0) (β := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B))
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B).snoc B)
      (.inl (.bv 0) : ITm Empty Φ 3) (Silmaril.coprod B S'))
    (.inr hXd)
  -- the continuation side
  have eR := Equiv.letBeta (pureEff := pe) (.inr (.inl .bv)) hr hd
  have hiR : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 3) (Ph (Φ := Φ) (n := n))) (.inr (.inl (.bv 0))) =
      pl (.inr (.inl (.bv 0))) (Ph (Φ := Φ) (n := n)) := by
    unfold ITm.instantiate
    rw [bsubst_pl]
    rfl
  rw [hiR, pl_Ph (.inr (.inl (.bv 0)) : ITm Empty Φ 2)] at eR
  have hv : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc (Silmaril.coprod C (R 0)))
      (.inl (.bv 0) : ITm Empty Φ 2) X := .inl .bv
  have eR' := LetIter.LocallyNameless.Regroup.case_inr (pe := pe) (A := B)
    (.inl .bv : Pure pe (.inl (.bv (0 : Fin 2)) : ITm Empty Φ 2)) hv
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc
      (Silmaril.coprod C (R 0))).snoc B) (.inl (.bv 0) : ITm Empty Φ 3) (Silmaril.coprod B S')) (.inr hXd)
  have hiX : ITm.instantiate (.inr (pl (.bv 0 : ITm Empty Φ 3) (hX (Φ := Φ) (n := n)))) (.inl (.bv 0)) =
      .inr (pl (.inl (.bv 0)) (hX (Φ := Φ) (n := n))) := by
    show ITm.inr (ITm.bsubst _ (pl _ _)) = _
    rw [bsubst_pl]
    rfl
  rw [hiX, pl_hX (.inl (.bv 0) : ITm Empty Φ 2)] at eR'
  have hCAd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (Silmaril.coprod C (R 0)))
      (pl (.bv 0) (hCA (Φ := Φ) (n := n))) S' := pl_hasType .bv (hCA_hasType R R' hR)
  have hMd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc M)
      (pl (.bv 0) (Positional.Iter.inj (n + 1) (.bv 0) : ITm Empty Φ 1)) S' :=
    pl_hasType .bv (inj_hasType (n + 1 + 1) R' (Fin.last (n + 1)) (by rw [hM]; exact .bv))
  have hv₂ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc (Silmaril.coprod C (R 0)))
      (.bv 0 : ITm Empty Φ 2) (Silmaril.coprod C (R 0)) := .bv
  have eR'' := LetIter.LocallyNameless.Regroup.case_inl (pe := pe) (B := M)
    (.bv : Pure pe (.bv (0 : Fin 2) : ITm Empty Φ 2)) hv₂ hCAd hMd
  rw [inst_pl_bv] at eR''
  exact e₁.trans (.case (.refl ht) (eL.trans eL') (eR.trans (eR'.trans (.inr eR''))))

include hR hM in
/-- **The first phase, continuing into `M`, post-composed with the regrouping**:
its continuation goes to the fresh row. -/
theorem wrapR_Ph {Y : Ty α} {t : ITm Empty Φ 1}
    (ht : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y) t (Silmaril.coprod B M)) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y)
      (.let₁ (.case t (.inl (.bv 0)) (.inr (.inr (.bv 0)))) (pl (.bv 0) (Ph (Φ := Φ) (n := n))))
      (.case t (.inl (.bv 0)) (.inr (pl (.bv 0) (Positional.Iter.inj (n + 1) (.bv 0) : ITm Empty Φ 1))))
      (Silmaril.coprod B S') := by
  have hP := Ph_hasType (Φ := Φ) (B := B) R R' M hR hM
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (Silmaril.coprod B X))
      (pl (.bv 0) (Ph (Φ := Φ) (n := n))) (Silmaril.coprod B S') := pl_hasType .bv hP
  have hXd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc X)
      (pl (.bv 0) (hX (Φ := Φ) (n := n))) S' := pl_hasType .bv (hX_hasType R R' M hR hM)
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B) (.inl (.bv 0) : ITm Empty Φ 2)
      (Silmaril.coprod B X) := .inl .bv
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc M)
      (.inr (.inr (.bv 0)) : ITm Empty Φ 2) (Silmaril.coprod B X) := .inr (.inr .bv)
  have e₁ := Equiv.bindLetCase (pureEff := pe) ht hl hr hd
  rw [underBinder_pl] at e₁
  have eL := Equiv.letBeta (pureEff := pe) (.inl .bv) hl hd
  have hiL : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 3) (Ph (Φ := Φ) (n := n))) (.inl (.bv 0)) =
      pl (.inl (.bv 0)) (Ph (Φ := Φ) (n := n)) := by
    unfold ITm.instantiate
    rw [bsubst_pl]
    rfl
  rw [hiL, pl_Ph (.inl (.bv 0) : ITm Empty Φ 2)] at eL
  have eL' := LetIter.LocallyNameless.Regroup.case_inl (pe := pe) (B := X)
    (.bv : Pure pe (.bv (0 : Fin 2) : ITm Empty Φ 2)) (.bv (ι := 0) (β := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B))
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B).snoc B)
      (.inl (.bv 0) : ITm Empty Φ 3) (Silmaril.coprod B S')) (.inr hXd)
  have eR := Equiv.letBeta (pureEff := pe) (.inr (.inr .bv)) hr hd
  have hiR : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 3) (Ph (Φ := Φ) (n := n))) (.inr (.inr (.bv 0))) =
      pl (.inr (.inr (.bv 0))) (Ph (Φ := Φ) (n := n)) := by
    unfold ITm.instantiate
    rw [bsubst_pl]
    rfl
  rw [hiR, pl_Ph (.inr (.inr (.bv 0)) : ITm Empty Φ 2)] at eR
  have hv : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc M) (.inr (.bv 0) : ITm Empty Φ 2) X :=
    .inr .bv
  have eR' := LetIter.LocallyNameless.Regroup.case_inr (pe := pe) (A := B)
    (.inr .bv : Pure pe (.inr (.bv (0 : Fin 2)) : ITm Empty Φ 2)) hv
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc M).snoc B)
      (.inl (.bv 0) : ITm Empty Φ 3) (Silmaril.coprod B S')) (.inr hXd)
  have hiX : ITm.instantiate (.inr (pl (.bv 0 : ITm Empty Φ 3) (hX (Φ := Φ) (n := n)))) (.inr (.bv 0)) =
      .inr (pl (.inr (.bv 0)) (hX (Φ := Φ) (n := n))) := by
    show ITm.inr (ITm.bsubst _ (pl _ _)) = _
    rw [bsubst_pl]
    rfl
  rw [hiX, pl_hX (.inr (.bv 0) : ITm Empty Φ 2)] at eR'
  have hCAd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (Silmaril.coprod C (R 0)))
      (pl (.bv 0) (hCA (Φ := Φ) (n := n))) S' := pl_hasType .bv (hCA_hasType R R' hR)
  have hMd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc M)
      (pl (.bv 0) (Positional.Iter.inj (n + 1) (.bv 0) : ITm Empty Φ 1)) S' :=
    pl_hasType .bv (inj_hasType (n + 1 + 1) R' (Fin.last (n + 1)) (by rw [hM]; exact .bv))
  have hv₂ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc M) (.bv 0 : ITm Empty Φ 2) M := .bv
  have eR'' := LetIter.LocallyNameless.Regroup.case_inr (pe := pe) (A := Silmaril.coprod C (R 0))
    (.bv : Pure pe (.bv (0 : Fin 2) : ITm Empty Φ 2)) hv₂ hCAd hMd
  rw [inst_pl_bv] at eR''
  exact e₁.trans (.case (.refl ht) (eL.trans eL') (eR.trans (eR'.trans (.inr eR''))))

include hR in
/-- **Swapping and then regrouping is post-composing with the inclusion of old
rows.** -/
theorem post_swap_hCA {Y : Ty α} {t : ITm Empty Φ 1}
    (ht : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y) t (Silmaril.coprod B (Silmaril.coprod (R 0) C))) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y)
      (.case (postI t) (.inl (.bv 0)) (.inr (pl (.bv 0) (hCA (Φ := Φ) (n := n)))))
      (.let₁ t (pl (.bv 0) (postMap (Φ := Φ) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1))))) (Silmaril.coprod B S') := by
  have hCAd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (Silmaril.coprod C (R 0)))
      (pl (.bv 0) (hCA (Φ := Φ) (n := n))) S' := pl_hasType .bv (hCA_hasType R R' hR)
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B) (.inl (.bv 0) : ITm Empty Φ 2)
      (Silmaril.coprod B (Silmaril.coprod C (R 0))) := .inl .bv
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc (Silmaril.coprod (R 0) C))
      (.inr swapI : ITm Empty Φ 2) (Silmaril.coprod B (Silmaril.coprod C (R 0))) := .inr swapI_hasType
  have hL : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B) (.inl (.bv 0) : ITm Empty Φ 2)
      (Silmaril.coprod B S') := .inl .bv
  have hR' : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc (Silmaril.coprod C (R 0)))
      (.inr (pl (.bv 0) (hCA (Φ := Φ) (n := n))) : ITm Empty Φ 2) (Silmaril.coprod B S') := .inr hCAd
  have cc := case_case (pe := pe) ht hl hr hL hR'
  have hub : ITm.underBinder (.inr (pl (.bv 0) (hCA (Φ := Φ) (n := n))) : ITm Empty Φ 2) =
      .inr (pl (.bv 0) (hCA (Φ := Φ) (n := n))) := congrArg ITm.inr (underBinder_pl _)
  have hil : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ 2) = .inl (.bv 0) := rfl
  rw [hub, hil] at cc
  have e₁ := LetIter.LocallyNameless.Regroup.case_inl (pe := pe) (B := Silmaril.coprod C (R 0))
    (.bv : Pure pe (.bv (0 : Fin 2) : ITm Empty Φ 2)) (.bv (ι := 0) (β := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B))
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc B).snoc B)
      (.inl (.bv 0) : ITm Empty Φ 3) (Silmaril.coprod B S')) (.inr hCAd)
  have hs : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc (Silmaril.coprod (R 0) C))
      (swapI : ITm Empty Φ 2) (Silmaril.coprod C (R 0)) := swapI_hasType
  have e₂ := Equiv.caseBetaR (pureEff := pe) hs
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc
      (Silmaril.coprod (R 0) C)).snoc B) (.inl (.bv 0) : ITm Empty Φ 3) (Silmaril.coprod B S')) (.inr hCAd)
  have e₃ := let_inr_comm (pe := pe) (A := B) hs hCAd
  have e₄ := equiv_pl (δ := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y)) (swap_hCA (pe := pe) (Φ := Φ) R R' hR)
  have hp₁ : pl (.bv 0 : ITm Empty Φ 2) (.let₁ swapI (pl (.bv 0) (hCA (Φ := Φ) (n := n))) : ITm Empty Φ 1) =
      .let₁ swapI (pl (.bv 0) (hCA (Φ := Φ) (n := n))) := by
    simp only [pl, ITm.bsubst]
    rw [← pl, bsubst_pl]
    rfl
  rw [hp₁] at e₄
  have hinc : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (R 0) C))
      (injTm (Φ := Φ) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1))) S' := by
    have := injTm_hasType (Φ := Φ) Fin.castSucc R R' hR
    rw [packed_succ] at this
    exact this
  have hincR : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y).snoc (Silmaril.coprod (R 0) C))
      (.inr (pl (.bv 0) (injTm (Φ := Φ) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1))))) (Silmaril.coprod B S') :=
    .inr (pl_hasType .bv hinc)
  have eB := Equiv.bindCase (pureEff := pe) ht hL hincR
  have hpm : ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ 2))
      (ITm.underBinder (.inr (pl (.bv 0) (injTm (Φ := Φ) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)))))) =
      pl (.bv 0 : ITm Empty Φ 2) (postMap (Φ := Φ) (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1))) := by
    rw [pl_postMap]
    show ITm.case _ _ (.inr (ITm.underBinder (pl (.bv 0) (caseTree _ _)))) = _
    rw [pl_caseTree, underBinder_caseTree]
    rfl
  rw [hpm] at eB
  have hinst : ITm.instantiate (.inl (.bv 0) : ITm Empty Φ 3) (.bv 0) = .inl (.bv 0) := rfl
  rw [hinst] at e₁
  exact cc.trans ((LetIter.LocallyNameless.Equiv.case (.refl ht) e₁ (e₂.trans (e₃.trans (.inr e₄)))).trans eB)

section Select

variable {T : Ty α} (Bn : Fin (n + 1 + 1) → ITm Empty Φ 1)

/-- Selecting row `j` of the reified graph's case tree. -/
theorem sel_bN (hBn : ∀ j, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' j)) (Bn j) T)
    (j : Fin (n + 1 + 1)) {Y : Ty α} (hY : R' j = Y) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc Y)
      (.let₁ (Positional.Iter.inj j.val (.bv 0)) (pl (.bv 0) (caseTree (m := 0) (n + 1 + 1) Bn))) (Bn j) T := by
  subst hY
  rw [pl_caseTree]
  have hv : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' j)) (.bv 0 : ITm Empty Φ 1) (R' j) := .bv
  have e₁ := let_inj_caseTree (pe := pe) (n + 1 + 1) R' Bn hBn j hv
  have e₂ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0))
    (pl_hasType (.bv (ι := 0)) (hBn j) : HasType Φ Γ₀
      (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' j)).snoc (R' j)) _ _)
  rw [show ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (Bn j)) (.bv 0) = Bn j by
    rw [inst_pl_bv (k := 0), LetIter.LocallyNameless.Regroup.pl_bv_zero]] at e₂
  exact e₁.trans e₂

include hR in
/-- Selecting rows `1, …, n` through `hC`. -/
theorem sel_hC (hBn : ∀ j, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' j)) (Bn j) T) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C)
      (.let₁ (hC (Φ := Φ) (n := n)) (pl (.bv 0) (caseTree (m := 0) (n + 1 + 1) Bn)))
      (caseTree n fun i => Bn ⟨i.val + 1, by omega⟩) T := by
  have hb := caseTree_hasType (β := BoundCtx.nil) (m := 0) (n + 1 + 1) R' Bn hBn
  have e₁ := let_caseTree (pe := pe) hb n (fun i => R i.succ) (fun i => Positional.Iter.inj (i.val + 1) (.bv 0))
    (fun i => inj_hasType (n + 1 + 1) R' ⟨i.val + 1, by omega⟩ (by
      rw [show (⟨i.val + 1, by omega⟩ : Fin (n + 1 + 1)) = i.succ.castSucc from Fin.ext rfl, hR]
      exact .bv)) (β := BoundCtx.nil)
  refine e₁.trans (caseTree_congr (pe := pe) (β := BoundCtx.nil) n (fun i => R i.succ) _ _ fun i => ?_)
  exact sel_bN R' Bn hBn ⟨i.val + 1, by omega⟩
    (by rw [show (⟨i.val + 1, by omega⟩ : Fin (n + 1 + 1)) = i.succ.castSucc from Fin.ext rfl, hR])

end Select

end Regroup

section Main

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem bsubst_Rk {m k : Nat} (r : ITm Empty Φ 1) (σ : Fin m → ITm Empty Φ k) (v : ITm Empty Φ m) :
    ITm.bsubst σ (LetIter.LocallyNameless.Regroup.Rk r v) = LetIter.LocallyNameless.Regroup.Rk r (ITm.bsubst σ v) := by
  simp [LetIter.LocallyNameless.Regroup.Rk, ITm.bsubst, ITm.upSub]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem bsubst_Pk {m k : Nat} (p : ITm Empty Φ 1) (σ : Fin m → ITm Empty Φ k) (v : ITm Empty Φ m) :
    ITm.bsubst σ (LetIter.LocallyNameless.Regroup.Pk p v) = LetIter.LocallyNameless.Regroup.Pk p (ITm.bsubst σ v) := by
  simp [LetIter.LocallyNameless.Regroup.Pk, ITm.bsubst, ITm.upSub]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem tail_caseTree {n exits : Nat} (g : FiniteCFG Φ (n + 1) exits 0) (R : Fin (n + 1) → Ty α) :
    Morphism.CaseIter.embed (tailL g R) = caseTree (m := 0) n fun i => flatTm (g.block i.succ) := by
  rw [tailL, embed_dispL _ _ (fun i h k => underIter k (flatTm (g.block ⟨i + 1, by simp at h; omega⟩)))
    (fun i h k => by rw [embed_underIterL, embed_flatL]) 0]
  exact dispatchG_caseTree n (fun i => R i.succ) (fun i => flatTm (g.block i.succ)) _ (fun i h k => rfl) 0

variable {n exits : Nat} {D : Fin exits → Ty α} {R : Fin (n + 1) → Ty α} {g : FiniteCFG Φ (n + 1) exits 0}

local notation "PB" => packedExitType (List.ofFn D)

omit [HasEff Φ ε] in
theorem uninline0_block_succ (s : Flat Φ (1 + exits) 1) (K : Flat Φ ((n + 1) + exits) 1) (i : Fin n) :
    (g.uninline0 s K).block ⟨i.val + 1, by omega⟩ = (g.block i.succ).reindex Fin.castSucc := by
  have h₁ : ¬ (i.val + 1 = n + 1) := by omega
  simp only [FiniteCFG.uninline0, h₁, ↓reduceDIte, Nat.add_one_ne_zero, ↓reduceIte]
  rfl

omit [HasEff Φ ε] in
theorem uninline0_block_zero (s : Flat Φ (1 + exits) 1) (K : Flat Φ ((n + 1) + exits) 1) :
    (g.uninline0 s K).block 0 = s.reindex fun _ => Fin.last (n + 1) := by
  simp [FiniteCFG.uninline0]

omit [HasEff Φ ε] in
theorem uninline0_block_last (s : Flat Φ (1 + exits) 1) (K : Flat Φ ((n + 1) + exits) 1) :
    (g.uninline0 s K).block (Fin.last (n + 1)) = K.reindex Fin.castSucc := by
  simp [FiniteCFG.uninline0]

/-- Leaf: the other rows, through the passive dispatcher. -/
theorem leaf_rows (w : Witness g BoundCtx.nil R D) (s : Flat Φ (1 + exits) 1) (K : Flat Φ ((n + 1) + exits) 1)
    (R' : Fin (n + 1 + 1) → Ty α) (M : Ty α) (hR : ∀ i : Fin (n + 1), R' i.castSucc = R i)
    (hM : R' (Fin.last (n + 1)) = M) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R))
      (.let₁ (LetIter.LocallyNameless.Regroup.Rk (Morphism.CaseIter.embed (postL (tailL g R))) (.bv 0))
        (pl (.bv 0) (Ph (Φ := Φ) (n := n))))
      (caseTree n fun i => flatTm ((g.uninline0 s K).block ⟨i.val + 1, by omega⟩)) (flatTy R' D) := by
  have hT : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R)) (Morphism.CaseIter.embed (tailL g R))
      (Silmaril.coprod PB (Silmaril.coprod (R 0) (tailTy R))) := by
    have := Morphism.CaseIter.embed_hasType (tailD w).toHasType
    rw [flatTy, packed_succ] at this
    exact this
  have hr := postI_hasType hT
  have hRk : LetIter.LocallyNameless.Regroup.Rk (Morphism.CaseIter.embed (postL (tailL g R))) (.bv 0 : ITm Empty Φ 1) =
      .case (postI (Morphism.CaseIter.embed (tailL g R))) (.inl (.bv 0)) (.inr (.inl (.bv 0))) := by
    simp only [LetIter.LocallyNameless.Regroup.Rk, LetIter.LocallyNameless.Regroup.pl_bv_zero, embed_postL]
  rw [hRk, tail_caseTree]
  rw [tail_caseTree] at hr hT
  have e₁ := wrapL_Ph (pe := pe) R R' M hR hM hr
  have e₂ := post_swap_hCA (pe := pe) R R' hR hT
  have hTt : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R)) (Morphism.CaseIter.embed (tailL g R))
      (flatTy R D) := Morphism.CaseIter.embed_hasType (tailD w).toHasType
  have e₃ := let_caseTree (pe := pe) (postMap_hasType (Φ := Φ) (D := D) Fin.castSucc R R' hR) n (fun i => R i.succ)
    (fun i => flatTm (g.block i.succ)) (fun i => flatTm_hasType' (w.block i.succ)) (β := BoundCtx.nil)
  have e₄ := caseTree_congr (pe := pe) (β := BoundCtx.nil) n (fun i => R i.succ) _
    (fun i => flatTm ((g.uninline0 s K).block ⟨i.val + 1, by omega⟩)) (fun i => by
      rw [uninline0_block_succ]
      exact reindex_equiv Fin.castSucc R R' hR (w.block i.succ))
  exact e₁.trans (e₂.trans (e₃.trans e₄))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_inj {k : Nat} (j : Nat) :
    ITm.underBinder (Positional.Iter.inj j (.bv 0) : ITm Empty Φ (k + 1)) = Positional.Iter.inj j (.bv 0) := by
  simp only [ITm.underBinder]
  rw [← ITm.bsubst_bv_eq_rename, bsubst_inj]
  rfl

/-- Leaf: the first phase, now a block continuing to the fresh row. -/
theorem leaf_first {M : Ty α} {s : Flat Φ (1 + exits) 1} (K : Flat Φ ((n + 1) + exits) 1)
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s)
    (R' : Fin (n + 1 + 1) → Ty α) (hR : ∀ i : Fin (n + 1), R' i.castSucc = R i)
    (hM : R' (Fin.last (n + 1)) = M) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0))
      (.let₁ (LetIter.LocallyNameless.Regroup.Pk (Morphism.CaseIter.embed (segL s)) (.bv 0))
        (pl (.bv 0) (Ph (Φ := Φ) (n := n))))
      (flatTm ((g.uninline0 s K).block 0)) (flatTy R' D) := by
  have hp := segTm_hasType ws
  have hPk : LetIter.LocallyNameless.Regroup.Pk (Morphism.CaseIter.embed (segL s)) (.bv 0 : ITm Empty Φ 1) =
      .case (Morphism.CaseIter.embed (segL s)) (.inl (.bv 0)) (.inr (.inr (.bv 0))) := by
    simp only [LetIter.LocallyNameless.Regroup.Pk, LetIter.LocallyNameless.Regroup.pl_bv_zero]
  rw [hPk]
  have e₁ := wrapR_Ph (pe := pe) R R' M hR hM hp
  rw [pl_inj_bv] at e₁
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)).snoc PB) (.inl (.bv 0) : ITm Empty Φ 2)
      (flatTy R' D) := .inl .bv
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)).snoc M)
      (.inr (Positional.Iter.inj (n + 1) (.bv 0)) : ITm Empty Φ 2) (flatTy R' D) :=
    .inr (inj_hasType (n + 1 + 1) R' (Fin.last (n + 1)) (by rw [hM]; exact .bv))
  have e₂ := Equiv.bindCase (pureEff := pe) hp hl hr
  have hpl : ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ 2))
      (ITm.underBinder (.inr (Positional.Iter.inj (n + 1) (.bv 0)) : ITm Empty Φ 2)) =
      pl (.bv 0 : ITm Empty Φ 2) (toRowMap (Φ := Φ) (Fin.last (n + 1))) := by
    simp only [pl, toRowMap, ITm.bsubst, ITm.upSub, Fin.cases_zero, bsubst_inj]
    show ITm.case _ _ (.inr (ITm.underBinder _)) = _
    rw [underBinder_inj]
    rfl
  rw [hpl] at e₂
  have e₃ := seg_reindex_equiv (pe := pe) (Fin.last (n + 1)) R' hM ws
  rw [uninline0_block_zero]
  exact e₁.trans (e₂.trans e₃)

/-- Leaf: the continuation, now the fresh row. -/
theorem leaf_cont {M : Ty α} (s : Flat Φ (1 + exits) 1) {K : Flat Φ ((n + 1) + exits) 1}
    (wK : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) K)
    (R' : Fin (n + 1 + 1) → Ty α) (hR : ∀ i : Fin (n + 1), R' i.castSucc = R i)
    (hM : R' (Fin.last (n + 1)) = M) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M)
      (.let₁ (LetIter.LocallyNameless.Regroup.Qk (Morphism.CaseIter.embed (postL (flatL K))) (.bv 0))
        (pl (.bv 0) (Ph (Φ := Φ) (n := n))))
      (flatTm ((g.uninline0 s K).block (Fin.last (n + 1)))) (flatTy R' D) := by
  have hK : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) (flatTm K)
      (Silmaril.coprod PB (Silmaril.coprod (R 0) (tailTy R))) := by
    have := flatTm_hasType' wK
    rw [flatTy, packed_succ] at this
    exact this
  have hQk : LetIter.LocallyNameless.Regroup.Qk (Morphism.CaseIter.embed (postL (flatL K))) (.bv 0 : ITm Empty Φ 1) =
      .case (postI (flatTm K)) (.inl (.bv 0)) (.inr (.inl (.bv 0))) := by
    simp only [LetIter.LocallyNameless.Regroup.Qk, LetIter.LocallyNameless.Regroup.pl_bv_zero, embed_postL,
      embed_flatL]
  rw [hQk]
  have e₁ := wrapL_Ph (pe := pe) R R' M hR hM (postI_hasType hK)
  have e₂ := post_swap_hCA (pe := pe) R R' hR hK
  have e₃ := reindex_equiv (pe := pe) Fin.castSucc R R' hR wK
  rw [uninline0_block_last]
  exact e₁.trans (e₂.trans e₃)

/-- **The un-inline step**: a row inlining a continuation after its first
segment is natively the reified graph with one fresh row. -/
theorem uninline0_equiv (w : Witness g BoundCtx.nil R D) {M : Ty α} {s : Flat Φ (1 + exits) 1}
    {K : Flat Φ ((n + 1) + exits) 1}
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) s)
    (wK : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) K) (hrow : g.block 0 = Flat.inlineAt K s)
    (R' : Fin (n + 1 + 1) → Ty α) (hR : ∀ i : Fin (n + 1), R' i.castSucc = R i) (hM : R' (Fin.last (n + 1)) = M)
    {i : Fin ((n + 1) + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a)
    (hi : i.val < n + 1) (da : LetCase.LocallyNameless.Derivation Φ Γ₀ BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.uninline0 s K) R') PB := by
  let c : RowChain Φ R D (R 0) := .cons M ws (.last wK)
  have E₁ := rowGraph_equiv_split (pe := pe) w c hrow hentry hi da
  rw [PChain.embed_splitTm] at E₁
  simp only [c, RowChain.pchain, RowChain.lastSeg, RowChain.mids, PChain.toChain, List.length_cons,
    List.length_nil, LetIter.LocallyNameless.Regroup.Chain.splitWith_cons',
    LetIter.LocallyNameless.Regroup.Chain.inlLast, LetIter.LocallyNameless.Regroup.Chain.splitWith_last'] at E₁
  -- names for the pieces
  set r₀ := Morphism.CaseIter.embed (postL (tailL g R)) with hr₀def
  set p₀ := Morphism.CaseIter.embed (segL s) with hp₀def
  set q₀ := Morphism.CaseIter.embed (postL (flatL K)) with hq₀def
  have hS := packed_succ R
  -- typings
  have hr₀ : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R)) r₀
      (Silmaril.coprod PB (Silmaril.coprod (tailTy R) (R 0))) := Morphism.CaseIter.embed_hasType (passiveD w).toHasType
  have hp₀ : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) p₀ (Silmaril.coprod PB M) := segTm_hasType ws
  have hq₀ : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) q₀
      (Silmaril.coprod PB (Silmaril.coprod (tailTy R) (R 0))) := Morphism.CaseIter.embed_hasType (lastD c).toHasType
  have hRk : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R))
      (LetIter.LocallyNameless.Regroup.Rk r₀ (.bv 0)) (Silmaril.coprod PB (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)) :=
    .case (pl_hasType .bv hr₀) (.inl .bv) (.inr (.inl .bv))
  have hPk : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0))
      (LetIter.LocallyNameless.Regroup.Pk p₀ (.bv 0)) (Silmaril.coprod PB (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)) :=
    .case (pl_hasType .bv hp₀) (.inl .bv) (.inr (.inr .bv))
  have hQk : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M)
      (LetIter.LocallyNameless.Regroup.Qk q₀ (.bv 0)) (Silmaril.coprod PB (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)) :=
    .case (pl_hasType .bv hq₀) (.inl .bv) (.inr (.inl .bv))
  have hRcp : (ITm.case (.bv 0) (LetIter.LocallyNameless.Regroup.Rk r₀ (.bv 0)) (LetIter.LocallyNameless.Regroup.Pk p₀ (.bv 0)) :
      ITm Empty Φ 1) = .case (.bv 0) (pl (.bv 0) (LetIter.LocallyNameless.Regroup.Rk r₀ (.bv 0)))
        (pl (.bv 0) (LetIter.LocallyNameless.Regroup.Pk p₀ (.bv 0))) := by
    simp only [pl, bsubst_Rk, bsubst_Pk]
    rfl
  rw [hRcp] at E₁
  -- the reified graph
  have wN := Witness.uninline0 w ws wK R' hR hM
  have hentry' : (g.uninline0 s K).entry = .br (Fin.castAdd exits (Fin.castSucc ⟨i.val, hi⟩)) a := by
    simp [FiniteCFG.uninline0, hentry, Flat.reindex, reindexLabel, hi]
  have hi' : (Fin.castAdd exits (Fin.castSucc (⟨i.val, hi⟩ : Fin (n + 1)))).val < n + 1 + 1 := by simp; omega
  have da' : LetCase.LocallyNameless.Derivation Φ Γ₀ BoundCtx.nil a
      (R' ⟨(Fin.castAdd exits (Fin.castSucc (⟨i.val, hi⟩ : Fin (n + 1)))).val, hi'⟩) :=
    castLD (by rw [show (⟨(Fin.castAdd exits (Fin.castSucc (⟨i.val, hi⟩ : Fin (n + 1)))).val, hi'⟩ : Fin (n + 1 + 1)) =
      Fin.castSucc ⟨i.val, hi⟩ from rfl, hR]) da
  have hA' := Positional.Iter.ofFn_at R' ⟨_, hi'⟩ rfl
  have E₂ := graphTm_equiv_loop (pe := pe) wN hentry' hi' hA' da'
  rw [graphBody_caseTree, embed_injL] at E₂
  set Bn : Fin (n + 1 + 1) → ITm Empty Φ 1 := fun j => flatTm ((g.uninline0 s K).block j) with hBn
  have hBnT : ∀ j, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' j)) (Bn j) (flatTy R' D) :=
    fun j => flatTm_hasType' (wN.block j)
  have hbN := caseTree_hasType (β := BoundCtx.nil) (m := 0) (n + 1 + 1) R' Bn hBnT
  -- the regrouping map
  have hXT := hX_hasType (Φ := Φ) R R' M hR hM
  have hpX : Pure pe (hX (Φ := Φ) (n := n)) := by
    have hc : Pure pe (hC (Φ := Φ) (n := n)) := permTm_pure n (fun i => i.val + 1)
    have hpl : ∀ {t : ITm Empty Φ 1}, Pure pe t → Pure pe (pl (.bv 0 : ITm Empty Φ 2) t) :=
      fun h => LetIter.LocallyNameless.Pure.bsubst (fun _ => .bv) h
    exact .case .bv (hpl (.case .bv (hpl hc) (hpl (inj_pure 0)))) (hpl (inj_pure _))
  have hPh := Ph_hasType (Φ := Φ) (B := PB) R R' M hR hM
  have plT : ∀ {k : Nat} {δ : BoundCtx (Ty α) k} {A T : Ty α} {t : ITm Empty Φ 1},
      HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) t T → HasType Φ Γ₀ (δ.snoc A) (pl (.bv 0) t) T :=
    fun h => pl_hasType .bv h
  -- the square: the split side
  have hX₀ : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M))
      (.bv 0 : ITm Empty Φ 1) (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M) := .bv
  have hRcpT : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (tailTy R) (R 0)))
      (.case (.bv 0) (pl (.bv 0) (LetIter.LocallyNameless.Regroup.Rk r₀ (.bv 0)))
        (pl (.bv 0) (LetIter.LocallyNameless.Regroup.Pk p₀ (.bv 0))))
      (Silmaril.coprod PB (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)) :=
    .case .bv (plT hRk) (plT hPk)
  have hBs := (HasType.case hX₀ (plT hRcpT) (plT hQk) :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)) _ _)
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc
      (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)).snoc PB) (.inl (.bv 0) : ITm Empty Φ 2) (flatTy R' D) :=
    .inl .bv
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc
      (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)).snoc (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M))
      (.inr (ITm.underBinder (hX (Φ := Φ) (n := n)))) (flatTy R' D) := .inr hXT.underBinder
  have eS₁ := Equiv.bindCase (pureEff := pe) hBs hl hr
  have hpost : (ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ 2))
      (ITm.underBinder (.inr (ITm.underBinder (hX (Φ := Φ) (n := n))))) : ITm Empty Φ 2) =
      pl (.bv 0) (Ph (Φ := Φ) (n := n)) := by
    rw [pl_Ph]
    show ITm.case _ _ (.inr (ITm.underBinder (ITm.underBinder _))) = _
    rw [PChain.ub_eq_pl, underBinder_pl]
    rfl
  rw [hpost] at eS₁
  have eS₂ := let_case_dist (pe := pe) (β := BoundCtx.nil) hRcpT hQk hPh
  have eS₃ := let_case_dist (pe := pe) (β := BoundCtx.nil) hRk hPk hPh
  have lR := leaf_rows (pe := pe) w s K R' M hR hM
  have lP := leaf_first (pe := pe) K ws R' hR hM (g := g)
  have lQ := leaf_cont (pe := pe) s wK R' hR hM (g := g)
  have eS := eS₁.trans (eS₂.trans (.case (.refl hX₀)
    (equiv_pl (eS₃.trans (.case (.refl .bv) (equiv_pl lR) (equiv_pl lP)))) (equiv_pl lQ)))
  -- the square: the graph side
  have hCAT := hCA_hasType (Φ := Φ) R R' hR
  have hMT : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M)
      (Positional.Iter.inj (n + 1) (.bv 0) : ITm Empty Φ 1) (packedExitType (List.ofFn R')) :=
    inj_hasType (n + 1 + 1) R' (Fin.last (n + 1)) (by rw [hM]; exact .bv)
  have hCT := hC_hasType (Φ := Φ) R R' hR
  have h0T : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0))
      (Positional.Iter.inj 0 (.bv 0) : ITm Empty Φ 1) (packedExitType (List.ofFn R')) :=
    inj_hasType (n + 1 + 1) R' 0 (by
      rw [show (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc from rfl, hR]
      exact .bv)
  have eT₁ := Equiv.letBeta (pureEff := pe) hpX hXT (pl_hasType (.bv (ι := 0)) hbN :
    HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M)).snoc
      (packedExitType (List.ofFn R'))) _ _)
  have hinst : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (caseTree (m := 0) (n + 1 + 1) Bn)) (hX (Φ := Φ) (n := n)) =
      ITm.instantiate (ITm.underBinder (caseTree (m := 0) (n + 1 + 1) Bn)) (hX (Φ := Φ) (n := n)) := by
    rw [PChain.ub_eq_pl]
  rw [hinst] at eT₁
  have eT₂ := let_case_dist (pe := pe) (β := BoundCtx.nil) hCAT hMT hbN
  have eT₃ := let_case_dist (pe := pe) (β := BoundCtx.nil) hCT h0T hbN
  have sC := sel_hC (pe := pe) R R' hR Bn hBnT
  have s0 := sel_bN (pe := pe) R' Bn hBnT 0 (hR 0)
  have sL := sel_bN (pe := pe) R' Bn hBnT (Fin.last (n + 1)) hM
  have eT := (Equiv.case (.refl hX₀) (equiv_pl (eT₃.trans (.case (.refl .bv) (equiv_pl sC) (equiv_pl s0))))
    (equiv_pl sL)).symm.trans (eT₂.symm.trans eT₁)
  have square := eS.trans eT
  -- uniformity
  have hA := Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl
  have hE : HasType Φ Γ₀ BoundCtx.nil (Positional.Iter.inj i.val (Morphism.CaseIter.embed a))
      (Silmaril.coprod (R 0) (tailTy R)) := by
    have := Morphism.CaseIter.embed_hasType (injLD i.val hA da).toHasType
    rw [embed_injL, hS] at this
    exact this
  have hentryT : Morphism.CaseIter.embed (rowEntry (0 + 1) (injL i.val a)) =
      .inl (.let₁ (Positional.Iter.inj i.val (Morphism.CaseIter.embed a)) swapI) := by
    simp only [rowEntry, injlL, Morphism.CaseIter.embed, embed_injL]
    rfl
  have hY : HasType Φ Γ₀ BoundCtx.nil (.let₁ (Positional.Iter.inj i.val (Morphism.CaseIter.embed a)) swapI)
      (Silmaril.coprod (tailTy R) (R 0)) := .let₁ hE swapI_hasType
  have ha₁ : HasType Φ Γ₀ BoundCtx.nil (Morphism.CaseIter.embed (rowEntry (0 + 1) (injL i.val a)))
      (Silmaril.coprod (Silmaril.coprod (tailTy R) (R 0)) M) := by
    rw [hentryT]
    exact .inl hY
  have U := Equiv.uniformity (pureEff := pe) ha₁ hXT hpX hBs hbN square
  -- the entry
  rw [hentryT] at U E₁
  have eE₁ := Equiv.bindCase (pureEff := pe) (.inl (B := M) hY) hCAT hMT
  have hXeq : (ITm.case (.bv 0) (ITm.underBinder (hCA (Φ := Φ) (n := n)))
      (ITm.underBinder (Positional.Iter.inj (n + 1) (.bv 0) : ITm Empty Φ 1)) : ITm Empty Φ 1) =
      hX (Φ := Φ) (n := n) := by
    rw [PChain.ub_eq_pl, PChain.ub_eq_pl]
    rfl
  rw [hXeq] at eE₁
  have eE₂ := Equiv.caseBetaL (pureEff := pe) hY hCAT hMT
  have eE₃ := Equiv.bindLet (pureEff := pe) hE swapI_hasType hCAT
  rw [PChain.ub_eq_pl] at eE₃
  have eE₄ := Equiv.let₁ (pureEff := pe) (.refl hE) (swap_hCA (pe := pe) (Φ := Φ) R R' hR)
  have hv : HasType Φ Γ₀ BoundCtx.nil (Morphism.CaseIter.embed a) (R ⟨i.val, hi⟩) :=
    Morphism.CaseIter.embed_hasType da.toHasType
  have eE₅ := let_inj_caseTree (pe := pe) (n + 1) R (fun j => Positional.Iter.inj (Fin.castSucc j).val (.bv 0))
    (fun j => inj_hasType (n + 1 + 1) R' j.castSucc (by rw [hR]; exact .bv)) ⟨i.val, hi⟩ hv
  rw [pl_inj_bv] at eE₅
  have eE₆ := let_inj (pe := pe) hv (n + 1 + 1) R' (Fin.castSucc ⟨i.val, hi⟩) (hR _)
  have entry := eE₁.symm.trans (eE₂.trans (eE₃.trans (eE₄.trans (eE₅.trans eE₆))))
  have hval : (Fin.castAdd exits (Fin.castSucc (⟨i.val, hi⟩ : Fin (n + 1)))).val = i.val := rfl
  rw [hval] at E₂
  exact E₁.trans (U.trans ((Equiv.iter entry (.refl hbN)).trans E₂.symm))
end Main

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
