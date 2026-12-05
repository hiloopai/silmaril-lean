module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow

/-! # Proofs: permuting rows is a derivable equivalence -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType bsubst_pl)

section CaseTree

variable {Φ : Type}

/-- A case tree on the packed value in the newest slot, with one-variable
branches read at that value. -/
def caseTree {m : Nat} : (n : Nat) → (Fin n → ITm Empty Φ 1) → ITm Empty Φ (m + 1)
  | 0, _ => .abort (.bv 0)
  | n + 1, B => .case (.bv 0) (pl (.bv 0) (B 0)) (caseTree n fun i => B i.succ)

theorem rename_caseTree : ∀ (n : Nat) (B : Fin n → ITm Empty Φ 1) {m k : Nat} (ρ : Fin (m + 1) → Fin (k + 1)),
    ρ 0 = 0 → ITm.rename ρ (caseTree n B) = caseTree n B
  | 0, _, _, _, ρ, h => by simp [caseTree, ITm.rename, h]
  | n + 1, B, _, _, ρ, h => by
    simp only [caseTree, ITm.rename, h, rename_pl]
    rw [rename_caseTree n _ (ITm.up ρ) rfl]
    rfl

theorem bsubst_caseTree : ∀ (n : Nat) (B : Fin n → ITm Empty Φ 1) {m k : Nat} (σ : Fin (m + 1) → ITm Empty Φ (k + 1)),
    σ 0 = .bv 0 → ITm.bsubst σ (caseTree n B) = caseTree n B
  | 0, _, _, _, σ, h => by simp [caseTree, ITm.bsubst, h]
  | n + 1, B, _, _, σ, h => by
    simp only [caseTree, ITm.bsubst, h, bsubst_pl]
    rw [bsubst_caseTree n _ (ITm.upSub σ) rfl]
    rfl

theorem underBinder_caseTree {m : Nat} (n : Nat) (B : Fin n → ITm Empty Φ 1) :
    ITm.underBinder (caseTree (m := m) n B) = caseTree n B :=
  rename_caseTree n B _ rfl

theorem pl_caseTree {m : Nat} (n : Nat) (B : Fin n → ITm Empty Φ 1) :
    pl (.bv 0 : ITm Empty Φ (m + 1)) (caseTree (m := 0) n B) = caseTree n B :=
  bsubst_caseTree n B _ rfl

end CaseTree

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

section Typing

omit [HasEff Φ ε] in
theorem caseTree_hasType {T : Ty α} : ∀ (n : Nat) (R : Fin n → Ty α) (B : Fin n → ITm Empty Φ 1),
    (∀ i, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R i)) (B i) T) →
    ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc (packedExitType (List.ofFn R))) (caseTree n B) T
  | 0, _, _, _, _, _ => .abort .bv
  | n + 1, R, B, hB, m, β => by
    rw [packed_succ]
    exact .case .bv (pl_hasType .bv (hB 0)) (caseTree_hasType n _ _ (fun i => hB i.succ))

omit [HasEff Φ ε] in
theorem inj_hasType {m : Nat} {β : BoundCtx (Ty α) m} {v : ITm Empty Φ m} :
    ∀ (n : Nat) (R : Fin n → Ty α) (i : Fin n), HasType Φ Γ₀ β v (R i) →
      HasType Φ Γ₀ β (Positional.Iter.inj i.val v) (packedExitType (List.ofFn R))
  | n + 1, R, i, hv => by
    rw [packed_succ]
    refine Fin.cases ?_ (fun j hv => ?_) i hv
    · exact fun hv => .inl hv
    · exact .inr (inj_hasType n (fun j => R j.succ) j hv)

end Typing

section Lets

/-- `let x (inr x)` is `inr x`. -/
theorem let_inr {n : Nat} {β : BoundCtx (Ty α) n} {A B : Ty α} {x : ITm Empty Φ n} (hx : HasType Φ Γ₀ β x B) :
    Equiv pe Γ₀ β (.let₁ x (.inr (.bv 0))) (.inr x) (Silmaril.coprod A B) :=
  (Equiv.caseBetaR (A := A) hx (.inl .bv) (.inr .bv)).symm.trans (Equiv.caseEta (.inr hx))

/-- `inr` commutes with a preceding binding. -/
theorem let_inr_comm {n : Nat} {β : BoundCtx (Ty α) n} {A X B : Ty α} {a : ITm Empty Φ n} {t : ITm Empty Φ (n + 1)}
    (ha : HasType Φ Γ₀ β a X) (ht : HasType Φ Γ₀ (β.snoc X) t B) :
    Equiv pe Γ₀ β (.let₁ a (.inr t)) (.inr (.let₁ a t)) (Silmaril.coprod A B) := by
  have e₁ := Equiv.bindLet (pureEff := pe) ha ht (.inr (A := A) (.bv (ι := 0)))
  have e₂ := let_inr (pe := pe) (A := A) (.let₁ ha ht)
  have e₃ := let_inr (pe := pe) (A := A) ht
  exact (Equiv.let₁ (.refl ha) e₃).symm.trans (e₁.symm.trans e₂)

/-- `let x (inj k x)` is `inj k x`. -/
theorem let_inj {m : Nat} {β : BoundCtx (Ty α) m} {X : Ty α} {a : ITm Empty Φ m} (ha : HasType Φ Γ₀ β a X) :
    ∀ (n : Nat) (R : Fin n → Ty α) (k : Fin n), R k = X →
      Equiv pe Γ₀ β (.let₁ a (Positional.Iter.inj k.val (.bv 0))) (Positional.Iter.inj k.val a)
        (packedExitType (List.ofFn R))
  | n + 1, R, k, hk => by
    rw [packed_succ]
    refine Fin.cases (fun hk => ?_) (fun j hk => ?_) k hk
    · subst hk
      exact let_inl ha
    · have ih := let_inj ha n (fun j => R j.succ) j hk
      have hb : HasType Φ Γ₀ (β.snoc X) (.bv 0 : ITm Empty Φ (m + 1)) ((fun j : Fin n => R j.succ) j) := by
        rw [show (fun j : Fin n => R j.succ) j = X from hk]
        exact .bv
      have hj := inj_hasType (β := β.snoc X) n (fun j => R j.succ) j hb
      exact (let_inr_comm ha hj).trans (.inr ih)

end Lets

section Dist

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_let_pl {k : Nat} (X K : ITm Empty Φ 1) :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (.let₁ X (pl (.bv 0 : ITm Empty Φ 2) K)) =
      .let₁ (pl (.bv 0) X) (pl (.bv 0) K) := by
  simp only [pl, ITm.bsubst]
  rw [← pl, ← pl, bsubst_pl]
  rfl

/-- **A binding after a case tree distributes into its branches.** -/
theorem let_caseTree {T T' : Ty α} {K : ITm Empty Φ 1}
    (hK : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) K T') :
    ∀ (n : Nat) (R : Fin n → Ty α) (B : Fin n → ITm Empty Φ 1),
      (∀ i, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R i)) (B i) T) →
      ∀ {m : Nat} {β : BoundCtx (Ty α) m},
        Equiv pe Γ₀ (β.snoc (packedExitType (List.ofFn R))) (.let₁ (caseTree n B) (pl (.bv 0) K))
          (caseTree n fun i => .let₁ (B i) (pl (.bv 0) K)) T'
  | 0, R, B, hB, m, β => by
    have h₁ : HasType Φ Γ₀ (β.snoc (packedExitType (List.ofFn R))) (.let₁ (caseTree 0 B) (pl (.bv 0) K)) T' :=
      .let₁ (caseTree_hasType 0 R B hB) (pl_hasType .bv hK)
    have h₂ : HasType Φ Γ₀ (β.snoc (packedExitType (List.ofFn R))) (caseTree 0 fun i => .let₁ (B i) (pl (.bv 0) K)) T' :=
      .abort .bv
    exact empty_equiv h₁ h₂
  | n + 1, R, B, hB, m, β => by
    rw [packed_succ]
    have hd : HasType Φ Γ₀ ((β.snoc (Silmaril.coprod (R 0) (tailTy R))).snoc T) (pl (.bv 0) K) T' :=
      pl_hasType .bv hK
    have e := Equiv.bindLetCase (pureEff := pe) (.bv (ι := 0)) (pl_hasType (.bv (ι := 0)) (hB 0))
      (caseTree_hasType (β := β.snoc (Silmaril.coprod (R 0) (tailTy R))) n _ _ (fun i => hB i.succ)) hd
    rw [underBinder_pl] at e
    have ih := let_caseTree hK n (fun i => R i.succ) (fun i => B i.succ) (fun i => hB i.succ)
      (β := β.snoc (Silmaril.coprod (R 0) (tailTy R)))
    refine e.trans ?_
    simp only [caseTree]
    rw [pl_let_pl]
    exact .case (.refl .bv) (.refl (.let₁ (pl_hasType (.bv (ι := 0)) (hB 0)) (pl_hasType .bv hK))) ih

/-- **A case tree selects the branch of an injection.** -/
theorem let_inj_caseTree {T : Ty α} :
    ∀ (n : Nat) (R : Fin n → Ty α) (B : Fin n → ITm Empty Φ 1),
      (∀ i, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R i)) (B i) T) →
      ∀ (i : Fin n) {m : Nat} {β : BoundCtx (Ty α) m} {v : ITm Empty Φ m}, HasType Φ Γ₀ β v (R i) →
        Equiv pe Γ₀ β (.let₁ (Positional.Iter.inj i.val v) (caseTree n B)) (.let₁ v (pl (.bv 0) (B i))) T
  | n + 1, R, B, hB, i, m, β, v, hv => by
    have hl : HasType Φ Γ₀ (β.snoc (R 0)) (pl (.bv 0) (B 0)) T := pl_hasType .bv (hB 0)
    have hr : HasType Φ Γ₀ (β.snoc (tailTy R)) (caseTree n fun i => B i.succ) T :=
      caseTree_hasType n _ _ (fun i => hB i.succ)
    refine Fin.cases (fun hv => ?_) (fun j hv => ?_) i hv
    · have e := Equiv.bindCase (pureEff := pe) (.inl (B := tailTy R) hv) hl hr
      rw [underBinder_pl, underBinder_caseTree] at e
      exact e.symm.trans (Equiv.caseBetaL hv hl hr)
    · have hj := inj_hasType n (fun j => R j.succ) j hv
      have e := Equiv.bindCase (pureEff := pe) (.inr (A := R 0) hj) hl hr
      rw [underBinder_pl, underBinder_caseTree] at e
      exact e.symm.trans ((Equiv.caseBetaR hj hl hr).trans
        (let_inj_caseTree n (fun j => R j.succ) (fun j => B j.succ) (fun j => hB j.succ) j hv))

end Dist

section Relabel

variable {n exits : Nat} {D : Fin exits → Ty α} (π : Equiv.Perm (Fin n)) (R : Fin n → Ty α)

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "S'" => packedExitType (List.ofFn fun j => R (π j))

/-- **The state bijection**: injection `i` to injection `π⁻¹ i`. -/
def permTm : ITm Empty Φ 1 := caseTree n fun i => Positional.Iter.inj (π.symm i).val (.bv 0)

/-- Post-composition of a block's result with the state bijection. -/
def postPerm : ITm Empty Φ 1 := .case (.bv 0) (.inl (.bv 0)) (.inr (pl (.bv 0) (permTm (Φ := Φ) π)))

omit [HasEff Φ ε] in
theorem permTm_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (permTm (Φ := Φ) π) S' :=
  caseTree_hasType n R _ fun i => inj_hasType n (fun j => R (π j)) (π.symm i) (by
    rw [show R (π (π.symm i)) = R i by rw [Equiv.apply_symm_apply]]
    exact .bv)

omit [HasEff Φ ε] in
theorem postPerm_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod PB S)) (postPerm (Φ := Φ) π)
      (Silmaril.coprod PB S') :=
  .case .bv (.inl .bv) (.inr (pl_hasType .bv (permTm_hasType π R)))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_postPerm {k : Nat} :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (postPerm (Φ := Φ) π) =
      .case (.bv 0) (.inl (.bv 0)) (.inr (caseTree n fun i => Positional.Iter.inj (π.symm i).val (.bv 0))) := by
  have h : ITm.bsubst (ITm.upSub fun _ : Fin 1 => (.bv 0 : ITm Empty Φ (k + 1)))
      (pl (.bv 0 : ITm Empty Φ 2) (permTm (Φ := Φ) π)) =
      caseTree n fun i => Positional.Iter.inj (π.symm i).val (.bv 0) := by
    rw [bsubst_pl]
    exact pl_caseTree n _
  show ITm.case _ _ (.inr (ITm.bsubst _ _)) = _
  rw [h]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_inj_bv {k : Nat} (j : Nat) :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (Positional.Iter.inj j (.bv 0)) = Positional.Iter.inj j (.bv 0) := by
  unfold pl
  rw [bsubst_inj]
  rfl

/-- **A block's result, post-composed with the state bijection, is the
relabeled block**, natively. Exits are unchanged. -/
theorem relabel_equiv :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
      Equiv pe Γ₀ γ (.let₁ (flatTm f) (pl (.bv 0) (postPerm (Φ := Φ) π))) (flatTm (f.relabel π.symm))
        (flatTy (fun j => R (π j)) D) := by
  intro m γ f w
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (flatTy R D))
      (pl (.bv 0) (postPerm (Φ := Φ) π)) (flatTy (fun j => R (π j)) D) :=
    pl_hasType .bv (postPerm_hasType π R)
  induction w with
  | @br k δ i a =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append R D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have hX := flatTm_hasType' (Body.br (L := append R D) (γ := δ) i a)
    have hl : HasType Φ Γ₀ (δ.snoc PB) (.inl (.bv 0) : ITm Empty Φ (k + 1)) (flatTy (fun j => R (π j)) D) := .inl .bv
    have hT : HasType Φ Γ₀ (δ.snoc S) (caseTree n fun i => Positional.Iter.inj (π.symm i).val (.bv 0)) S' :=
      caseTree_hasType n R _ fun i => inj_hasType n (fun j => R (π j)) (π.symm i) (by
        rw [show R (π (π.symm i)) = R i by rw [Equiv.apply_symm_apply]]
        exact .bv)
    have hr : HasType Φ Γ₀ (δ.snoc S) (.inr (caseTree n fun i => Positional.Iter.inj (π.symm i).val (.bv 0)))
        (flatTy (fun j => R (π j)) D) := .inr hT
    have eB := Equiv.bindCase (pureEff := pe) hX hl hr
    have hu : ITm.underBinder (.inr (caseTree n fun i => Positional.Iter.inj (π.symm i).val (.bv 0)) :
        ITm Empty Φ (k + 1)) = .inr (caseTree n fun i => Positional.Iter.inj (π.symm i).val (.bv 0)) :=
      congrArg ITm.inr (underBinder_caseTree n _)
    have hi : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (k + 1)) = .inl (.bv 0) := rfl
    rw [hu, hi] at eB
    rw [pl_postPerm]
    by_cases h : i.val < n
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hroute' : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).relabel π.symm) =
          .inr (Positional.Iter.inj (π.symm ⟨i.val, h⟩).val (Morphism.CaseIter.embed a.1)) := by
        simp [Flat.relabel, relabelLabel, flatTm, routeTm, h]
      have ha' : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R ⟨i.val, h⟩) := by
        have e : append R D i = R ⟨i.val, h⟩ := SSA.FiniteSum.append_left R D ⟨i.val, h⟩
        rw [← e]
        exact ha
      have hj := inj_hasType n R ⟨i.val, h⟩ ha'
      rw [hroute] at eB ⊢
      rw [hroute']
      have e₁ := Equiv.caseBetaR (pureEff := pe) hj hl hr
      have e₂ := let_inr_comm (pe := pe) (A := PB) hj hT
      have e₃ := let_inj_caseTree (pe := pe) n R (fun i => Positional.Iter.inj (π.symm i).val (.bv 0)) (fun i => inj_hasType n (fun j => R (π j)) (π.symm i) (by
        rw [show R (π (π.symm i)) = R i by rw [Equiv.apply_symm_apply]]
        exact .bv)) ⟨i.val, h⟩ ha'
      rw [pl_inj_bv] at e₃
      have e₄ := let_inj (pe := pe) ha' n (fun j => R (π j)) (π.symm ⟨i.val, h⟩) (by simp)
      exact eB.symm.trans (e₁.trans (e₂.trans (.inr (e₃.trans e₄))))
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hroute' : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).relabel π.symm) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [Flat.relabel, relabelLabel, flatTm, routeTm, h]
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

end Relabel

section Graph

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underIter_eq_pl (k : Nat) (t : ITm Empty Φ (0 + 1)) :
    underIter k t = pl (.bv 0 : ITm Empty Φ (0 + k + 1)) t := by
  rw [underIter_eq, pl_eq_rename]
  refine ITm.rename_congr (fun i => ?_) t
  rw [Fin.fin_one_eq_zero i]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem dispatchG_nil {c k : Nat} : ∀ (Ls : List (Ty α)) (_ : Ls = [])
    (code : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1)),
    dispatchG Ls code k = .abort (.bv 0) := by
  rintro _ rfl code
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem dispatchG_caseTree : ∀ (n : Nat) (R : Fin n → Ty α) (B : Fin n → ITm Empty Φ 1)
    (code : (i : Nat) → i < (List.ofFn R).length → (k : Nat) → ITm Empty Φ (0 + k + 1)),
    (∀ i h k, code i h k = underIter k (B ⟨i, by simpa using h⟩)) →
    ∀ k, dispatchG (List.ofFn R) code k = caseTree (m := 0 + k) n B
  | 0, R, B, code, _, k => dispatchG_nil _ List.ofFn_zero code
  | n + 1, R, B, code, hc, k => by
    rw [dispatchG_cons _ (List.ofFn_succ (f := R)), hc, underIter_eq_pl]
    simp only [caseTree]
    congr 1
    exact dispatchG_caseTree n (fun i => R i.succ) (fun i => B i.succ) _ (fun i h k => hc (i + 1) _ k) (k + 1)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem graphBody_caseTree {n exits : Nat} (g : FiniteCFG Φ n exits 0) (R : Fin n → Ty α) :
    Morphism.CaseIter.embed (graphBodyL g R) = caseTree (m := 0) n fun i => flatTm (g.block i) := by
  rw [embed_graphBodyL]
  exact dispatchG_caseTree n R (fun i => flatTm (g.block i)) (graphCode g R) (fun i h k => rfl) 0

theorem caseTree_congr {T : Ty α} : ∀ (n : Nat) (R : Fin n → Ty α) (B₁ B₂ : Fin n → ITm Empty Φ 1),
    (∀ i, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R i)) (B₁ i) (B₂ i) T) →
    ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      Equiv pe Γ₀ (β.snoc (packedExitType (List.ofFn R))) (caseTree n B₁) (caseTree n B₂) T
  | 0, _, _, _, _, _, _ => .refl (.abort .bv)
  | n + 1, R, B₁, B₂, h, m, β => by
    rw [packed_succ]
    exact .case (.refl .bv) (equiv_pl (h 0))
      (caseTree_congr n (fun i => R i.succ) _ _ (fun i => h i.succ))

omit [HasTy Φ (Ty α)] in
theorem inj_pure {m : Nat} : ∀ (k : Nat), Pure pe (Positional.Iter.inj k (.bv 0 : ITm Empty Φ (m + 1)))
  | 0 => .inl .bv
  | k + 1 => .inr (inj_pure k)

omit [HasTy Φ (Ty α)] in
theorem permTm_pure {m : Nat} (n : Nat) (σ : Fin n → Nat) :
    Pure pe (caseTree (m := m) n fun i => Positional.Iter.inj (σ i) (.bv 0 : ITm Empty Φ 1)) := by
  induction n generalizing m with
  | zero => exact .abort .bv
  | succ n ih =>
    refine .case .bv ?_ (ih (fun i => σ i.succ))
    rw [pl_inj_bv]
    exact inj_pure _

end Graph

section Main

variable {n exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} {g : FiniteCFG Φ n exits 0}

local notation "PB" => packedExitType (List.ofFn D)

/-- **Permuting rows is a derivable equivalence.** The compiled graph is
natively (LetIter `Equiv`) the compiled permuted graph, by uniformity along
the typed bijection of state injections. -/
theorem permute_equiv (π : Equiv.Perm (Fin n)) (w : Witness g BoundCtx.nil R D)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a) (hi : i.val < n)
    (da : LetCase.LocallyNameless.Derivation Φ Γ₀ BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.permute π) (fun j => R (π j))) PB := by
  have hA := Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl
  have E₁ := graphTm_equiv_loop (pe := pe) w hentry hi hA da
  have hentry' : (g.permute π).entry = .br (Fin.castAdd exits (π.symm ⟨i.val, hi⟩)) a := by
    simp [FiniteCFG.permute, hentry, Flat.relabel, relabelLabel, hi]
  have hj : (Fin.castAdd exits (π.symm ⟨i.val, hi⟩)).val < n := (π.symm ⟨i.val, hi⟩).isLt
  have da' : LetCase.LocallyNameless.Derivation Φ Γ₀ BoundCtx.nil a
      ((fun k => R (π k)) ⟨(Fin.castAdd exits (π.symm ⟨i.val, hi⟩)).val, hj⟩) :=
    castLD (by simp) da
  have hA' := Positional.Iter.ofFn_at (fun k => R (π k)) ⟨_, hj⟩ rfl
  have E₂ := graphTm_equiv_loop (pe := pe) (w.permute π) hentry' hj hA' da'
  rw [graphBody_caseTree] at E₁ E₂
  rw [embed_injL] at E₁ E₂
  -- the pieces
  have hBh : ∀ k, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Positional.Iter.inj (π.symm k).val (.bv 0)) (packedExitType (List.ofFn fun j => R (π j))) :=
    fun k => inj_hasType n (fun j => R (π j)) (π.symm k) (by
      rw [show R (π (π.symm k)) = R k by rw [Equiv.apply_symm_apply]]
      exact .bv)
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB' := fun k => flatTm_hasType' ((w.permute π).block k)
  have hb := caseTree_hasType (β := BoundCtx.nil) n R _ hB
  have hb' := caseTree_hasType (β := BoundCtx.nil) n (fun j => R (π j)) _ hB'
  have hb'₀ := caseTree_hasType (β := BoundCtx.nil) (m := 0) n (fun j => R (π j)) _ hB'
  have hh := permTm_hasType (Φ := Φ) π R
  have hp : Pure pe (permTm (Φ := Φ) π) := permTm_pure n _
  have ha : HasType Φ Γ₀ BoundCtx.nil (Positional.Iter.inj i.val (Morphism.CaseIter.embed a))
      (packedExitType (List.ofFn R)) := by
    rw [← embed_injL]
    exact Morphism.CaseIter.embed_hasType (injLD i.val hA da).toHasType
  -- the uniformity square
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType (List.ofFn R))).snoc PB)
      (.inl (.bv 0) : ITm Empty Φ 2) (flatTy (fun j => R (π j)) D) := .inl .bv
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType (List.ofFn R))).snoc
      (packedExitType (List.ofFn R))) (.inr (ITm.underBinder (permTm (Φ := Φ) π))) (flatTy (fun j => R (π j)) D) :=
    .inr hh.underBinder
  have eL₁ := Equiv.bindCase (pureEff := pe) hb hl hr
  have hpost : (ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ 2))
      (ITm.underBinder (.inr (ITm.underBinder (permTm (Φ := Φ) π)))) : ITm Empty Φ 2) =
      pl (.bv 0) (postPerm (Φ := Φ) π) := by
    rw [pl_postPerm]
    show ITm.case _ _ (.inr (ITm.underBinder (ITm.underBinder (caseTree n _)))) = _
    rw [underBinder_caseTree, underBinder_caseTree]
    rfl
  rw [hpost] at eL₁
  have eL₂ := let_caseTree (pe := pe) (postPerm_hasType π R) n R _ hB (β := BoundCtx.nil)
  have eL₃ := caseTree_congr (pe := pe) (β := BoundCtx.nil) n R _ _ (fun k => relabel_equiv (pe := pe) π R (w.block k))
  have hub : ITm.underBinder (caseTree (m := 0) n fun k => flatTm ((g.permute π).block k)) =
      pl (.bv 0 : ITm Empty Φ 2) (caseTree (m := 0) n fun k => flatTm ((g.permute π).block k)) := by
    rw [underBinder_caseTree, pl_caseTree]
  have eR₁ := Equiv.letBeta (pureEff := pe) hp hh (pl_hasType (.bv (ι := 0)) hb'₀)
  have hinst : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2)
      (caseTree (m := 0) n fun k => flatTm ((g.permute π).block k))) (permTm (Φ := Φ) π) =
      ITm.instantiate (ITm.underBinder (caseTree (m := 0) n fun k => flatTm ((g.permute π).block k)))
        (permTm (Φ := Φ) π) := by rw [hub]
  rw [hinst] at eR₁
  have eR₂ := let_caseTree (pe := pe) hb'₀ n R _ hBh (β := BoundCtx.nil)
  have eR₃ := caseTree_congr (pe := pe) (β := BoundCtx.nil) n R _
    (fun k => flatTm ((g.block k).relabel π.symm)) (fun k => by
      have e₁ := let_inj_caseTree (pe := pe) n (fun j => R (π j)) _ hB' (π.symm k)
        (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (v := .bv 0) (by
          rw [show R (π (π.symm k)) = R k by rw [Equiv.apply_symm_apply]]
          exact .bv)
      rw [← pl_caseTree (m := 1)] at e₁
      have hbk : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc (R k))
          (pl (.bv 0) (flatTm ((g.permute π).block (π.symm k)))) (flatTy (fun j => R (π j)) D) := by
        have hk := hB' (π.symm k)
        simp only [Equiv.apply_symm_apply] at hk
        exact pl_hasType .bv hk
      have e₂ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0)) hbk
      have hi₂ : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (flatTm ((g.permute π).block (π.symm k)))) (.bv 0) =
          flatTm ((g.block k).relabel π.symm) := by
        simp only [ITm.instantiate, bsubst_pl]
        rw [show (ITm.bsubst (Fin.cases (.bv 0) fun i => .bv i) (.bv 0 : ITm Empty Φ 2) : ITm Empty Φ 1) = .bv 0 from rfl,
          LetIter.LocallyNameless.Regroup.pl_bv_zero]
        simp [FiniteCFG.permute]
      rw [hi₂] at e₂
      exact e₁.trans e₂)
  have square := eL₁.trans (eL₂.trans (eL₃.trans (eR₃.symm.trans (eR₂.symm.trans eR₁))))
  have U := Equiv.uniformity (pureEff := pe) ha hh hp hb hb' square
  -- the entry
  have eE₁ := let_inj_caseTree (pe := pe) n R _ hBh ⟨i.val, hi⟩ (Morphism.CaseIter.embed_hasType da.toHasType)
  rw [pl_inj_bv] at eE₁
  have eE₂ := let_inj (pe := pe) (Morphism.CaseIter.embed_hasType da.toHasType) n (fun j => R (π j))
    (π.symm ⟨i.val, hi⟩) (by simp)
  exact E₁.trans (U.trans ((Equiv.iter (eE₁.trans eE₂) (.refl hb')).trans E₂.symm))

end Main

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
