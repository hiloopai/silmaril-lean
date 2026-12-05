module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent

/-! # Proofs: collapsing a closed silent component -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

section Pure

omit [HasTy Φ (Ty α)] in
/-- Operation-free operands compile to pure terms. -/
theorem pure_embed : ∀ {m : Nat} (t : LetCase.LocallyNameless.Tm Empty Φ m), opFree t = true →
    Pure pe (Morphism.CaseIter.embed t)
  | _, .fv x, _ => x.elim
  | _, .bv _, _ => .bv
  | _, .op _ _, h => by simp [opFree] at h
  | _, .let₁ a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .let₁ (pure_embed a h.1) (pure_embed b h.2)
  | _, .unit, _ => .unit
  | _, .pair a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .pair (pure_embed a h.1) (pure_embed b h.2)
  | _, .let₂ a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .let₂ (pure_embed a h.1) (pure_embed b h.2)
  | _, .inl a, h => .inl (pure_embed a (by simpa [opFree] using h))
  | _, .inr a, h => .inr (pure_embed a (by simpa [opFree] using h))
  | _, .case e l r, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .case (pure_embed e h.1.1) (pure_embed l h.1.2) (pure_embed r h.2)
  | _, .abort a, h => .abort (pure_embed a (by simpa [opFree] using h))

/-- The canonical silent continuation: continue at row `k` with `()`. -/
def spinTm {m : Nat} (k : Nat) : ITm Empty Φ m := .inr (Positional.Iter.inj k .unit)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem bsubst_inj_unit {m m' : Nat} (σ : Fin m → ITm Empty Φ m') :
    ∀ k : Nat, ITm.bsubst σ (Positional.Iter.inj k (.unit : ITm Empty Φ m)) = Positional.Iter.inj k .unit
  | 0 => rfl
  | k + 1 => by simp only [Positional.Iter.inj, ITm.bsubst, bsubst_inj_unit σ k]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem rename_inj_unit {m m' : Nat} (ρ : Fin m → Fin m') :
    ∀ k : Nat, ITm.rename ρ (Positional.Iter.inj k (.unit : ITm Empty Φ m)) = Positional.Iter.inj k .unit
  | 0 => rfl
  | k + 1 => by simp only [Positional.Iter.inj, ITm.rename, rename_inj_unit ρ k]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem bsubst_spinTm {m m' : Nat} (σ : Fin m → ITm Empty Φ m') (k : Nat) :
    ITm.bsubst σ (spinTm (Φ := Φ) (m := m) k) = spinTm k := by
  simp only [spinTm, ITm.bsubst, bsubst_inj_unit]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_spinTm {m : Nat} (k : Nat) :
    ITm.underBinder (spinTm (Φ := Φ) (m := m + 1) k) = spinTm k := by
  simp only [spinTm, ITm.underBinder, ITm.rename, rename_inj_unit]

theorem inj_unit_pure {m : Nat} : ∀ k : Nat, Pure pe (Positional.Iter.inj k (.unit : ITm Empty Φ m))
  | 0 => .inl .unit
  | k + 1 => .inr (inj_unit_pure k)

variable {T : Ty α} {k : Nat}
  (hK : ∀ {m : Nat} {γ : BoundCtx (Ty α) m}, HasType Φ (Ctx.nil : Ctx Empty (Ty α)) γ (spinTm k) T)

include hK in
/-- A pure binding before the silent continuation is dropped. -/
theorem let_spin {m : Nat} {γ : BoundCtx (Ty α) m} {A : Ty α} {a : ITm Empty Φ m} (hp : Pure pe a)
    (ha : HasType Φ Γ₀ γ a A) : Equiv pe Γ₀ γ (.let₁ a (spinTm k)) (spinTm k) T := by
  have e := Equiv.letBeta (pureEff := pe) hp ha (hK (γ := γ.snoc A))
  rwa [ITm.instantiate, bsubst_spinTm] at e

include hK in
/-- **A pure case whose branches both continue silently is the silent continuation.** -/
theorem case_spin {m : Nat} {γ : BoundCtx (Ty α) m} {A B : Ty α} {e : ITm Empty Φ m} (hp : Pure pe e)
    (he : HasType Φ Γ₀ γ e (Silmaril.coprod A B)) :
    Equiv pe Γ₀ γ (.case e (spinTm k) (spinTm k)) (spinTm k) T := by
  have hl : HasType Φ Γ₀ (γ.snoc A) (.inl (.bv 0) : ITm Empty Φ (m + 1)) (Silmaril.coprod A B) := .inl .bv
  have hr : HasType Φ Γ₀ (γ.snoc B) (.inr (.bv 0) : ITm Empty Φ (m + 1)) (Silmaril.coprod A B) := .inr .bv
  have e₁ := Equiv.bindLetCase (pureEff := pe) he hl hr (hK (γ := γ.snoc (Silmaril.coprod A B)))
  rw [underBinder_spinTm] at e₁
  have e₂ : Equiv pe Γ₀ γ (.let₁ (.case e (.inl (.bv 0)) (.inr (.bv 0))) (spinTm k)) (spinTm k) T :=
    (Equiv.let₁ (Equiv.caseEta he) (.refl hK)).trans (let_spin hK hp he)
  have e₃ : Equiv pe Γ₀ γ (.case e (.let₁ (.inl (.bv 0)) (spinTm k)) (.let₁ (.inr (.bv 0)) (spinTm k)))
      (.case e (spinTm k) (spinTm k)) T :=
    .case (.refl he) (let_spin hK (.inl .bv) hl) (let_spin hK (.inr .bv) hr)
  exact e₃.symm.trans (e₁.symm.trans e₂)

end Pure

section Collapse

variable {n n₂ exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} {R₂ : Fin n₂ → Ty α}
  (inC : Fin n → Bool) (τ : Fin n → Fin n₂) (spin : Fin n₂)
  (hτ : ∀ k, inC k = false → R₂ (τ k) = R k) (hspin : R₂ spin = .unit)

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "S₂" => packedExitType (List.ofFn R₂)

/-- The state quotient at row `k`: rows of `C` go to `spin` with `()`. -/
def qBranch (k : Fin n) : ITm Empty Φ 1 :=
  if inC k then Positional.Iter.inj spin.val .unit else Positional.Iter.inj (τ k).val (.bv 0)

/-- **The state quotient**, a pure case tree. -/
def qTm : ITm Empty Φ 1 := caseTree n (qBranch (Φ := Φ) inC τ spin)

def qPost : ITm Empty Φ 1 := .case (.bv 0) (.inl (.bv 0)) (.inr (pl (.bv 0) (qTm (Φ := Φ) inC τ spin)))

include hτ hspin in
omit [HasEff Φ ε] in
theorem qBranch_hasType (k : Fin n) :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (qBranch (Φ := Φ) inC τ spin k) S₂ := by
  unfold qBranch
  by_cases h : inC k = true
  · simp only [h, ↓reduceIte]
    exact inj_hasType n₂ R₂ spin (by rw [hspin]; exact .unit)
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact inj_hasType n₂ R₂ (τ k) (by rw [hτ k h]; exact .bv)

theorem qBranch_pure (k : Fin n) : Pure pe (qBranch (Φ := Φ) inC τ spin k) := by
  unfold qBranch
  split
  · exact inj_unit_pure _
  · exact inj_pure _

omit [HasTy Φ (Ty α)] in
theorem caseTree_pure {m : Nat} : ∀ (n : Nat) (B : Fin n → ITm Empty Φ 1), (∀ k, Pure pe (B k)) →
    Pure pe (caseTree (m := m) n B)
  | 0, _, _ => .abort .bv
  | n + 1, B, h => .case .bv (by
      unfold pl
      exact (h 0).bsubst (fun _ => .bv)) (caseTree_pure n _ (fun k => h k.succ))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_qPost {k : Nat} :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (qPost (Φ := Φ) inC τ spin) =
      .case (.bv 0) (.inl (.bv 0)) (.inr (caseTree n (qBranch (Φ := Φ) inC τ spin))) := by
  have h : ITm.bsubst (ITm.upSub fun _ : Fin 1 => (.bv 0 : ITm Empty Φ (k + 1)))
      (pl (.bv 0 : ITm Empty Φ 2) (qTm (Φ := Φ) inC τ spin)) = caseTree n (qBranch (Φ := Φ) inC τ spin) := by
    rw [bsubst_pl]
    exact pl_caseTree n _
  show ITm.case _ _ (.inr (ITm.bsubst _ _)) = _
  rw [h]
  rfl

include hτ hspin in
omit [HasEff Φ ε] in
theorem qPost_hasType :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod PB S)) (qPost (Φ := Φ) inC τ spin)
      (Silmaril.coprod PB S₂) :=
  .case .bv (.inl .bv) (.inr (pl_hasType .bv (caseTree_hasType n R _ (qBranch_hasType inC τ spin hτ hspin))))

include hτ hspin in
/-- **The quotient after a block is the collapsed block.** -/
theorem collapse_post :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
      Equiv pe Γ₀ γ (.let₁ (flatTm f) (pl (.bv 0) (qPost (Φ := Φ) inC τ spin)))
        (flatTm (f.collapse inC τ spin)) (flatTy R₂ D) := by
  intro m γ f w
  have hd : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (flatTy R D))
      (pl (.bv 0) (qPost (Φ := Φ) inC τ spin)) (flatTy R₂ D) :=
    pl_hasType .bv (qPost_hasType inC τ spin hτ hspin)
  induction w with
  | @br k δ i a =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append R D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have hX := flatTm_hasType' (Body.br (L := append R D) (γ := δ) i a)
    have hl : HasType Φ Γ₀ (δ.snoc PB) (.inl (.bv 0) : ITm Empty Φ (k + 1)) (flatTy R₂ D) := .inl .bv
    have hT : HasType Φ Γ₀ (δ.snoc S) (caseTree n (qBranch (Φ := Φ) inC τ spin)) S₂ :=
      caseTree_hasType n R _ (qBranch_hasType inC τ spin hτ hspin)
    have hr : HasType Φ Γ₀ (δ.snoc S) (.inr (caseTree n (qBranch (Φ := Φ) inC τ spin))) (flatTy R₂ D) := .inr hT
    have eB := Equiv.bindCase (pureEff := pe) hX hl hr
    have hu : ITm.underBinder (.inr (caseTree n (qBranch (Φ := Φ) inC τ spin)) : ITm Empty Φ (k + 1)) =
        .inr (caseTree n (qBranch (Φ := Φ) inC τ spin)) :=
      congrArg ITm.inr (underBinder_caseTree n _)
    have hi : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (k + 1)) = .inl (.bv 0) := rfl
    rw [hu, hi] at eB
    rw [pl_qPost]
    by_cases h : i.val < n
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have ha' : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R ⟨i.val, h⟩) := by
        have e : append R D i = R ⟨i.val, h⟩ := SSA.FiniteSum.append_left R D ⟨i.val, h⟩
        rw [← e]
        exact ha
      have hj := inj_hasType n R ⟨i.val, h⟩ ha'
      rw [hroute] at eB ⊢
      have e₁ := Equiv.caseBetaR (pureEff := pe) hj hl hr
      have e₂ := let_inr_comm (pe := pe) (A := PB) hj hT
      have e₃ := let_inj_caseTree (pe := pe) n R (qBranch inC τ spin) (qBranch_hasType inC τ spin hτ hspin)
        ⟨i.val, h⟩ ha'
      by_cases hc : inC ⟨i.val, h⟩ = true
      · have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).collapse inC τ spin) =
            .let₁ (Morphism.CaseIter.embed a.1) (spinTm spin.val) := by
          simp [Flat.collapse, flatTm, routeTm, h, hc, spinTm, Morphism.CaseIter.embed]
        rw [hcol]
        simp only [qBranch, hc, ↓reduceIte] at e₃
        rw [show pl (.bv 0 : ITm Empty Φ (k + 1)) (Positional.Iter.inj spin.val .unit : ITm Empty Φ 1) =
          Positional.Iter.inj spin.val .unit from bsubst_inj_unit _ _] at e₃
        have hs : HasType Φ Γ₀ (δ.snoc (R ⟨i.val, h⟩)) (Positional.Iter.inj spin.val (.unit : ITm Empty Φ (k + 1))) S₂ :=
          inj_hasType n₂ R₂ spin (by rw [hspin]; exact .unit)
        have e₄ := let_inr_comm (pe := pe) (A := PB) ha' hs
        exact eB.symm.trans (e₁.trans (e₂.trans ((Equiv.inr e₃).trans e₄.symm)))
      · simp only [Bool.not_eq_true] at hc
        have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).collapse inC τ spin) =
            .inr (Positional.Iter.inj (τ ⟨i.val, h⟩).val (Morphism.CaseIter.embed a.1)) := by
          simp [Flat.collapse, flatTm, routeTm, h, hc]
        rw [hcol]
        simp only [qBranch, hc, Bool.false_eq_true, ↓reduceIte] at e₃
        rw [pl_inj_bv] at e₃
        have e₄ := let_inj (pe := pe) ha' n₂ R₂ (τ ⟨i.val, h⟩) (hτ _ hc)
        exact eB.symm.trans (e₁.trans (e₂.trans (.inr (e₃.trans e₄))))
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).collapse inC τ spin) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [Flat.collapse, flatTm, routeTm, h]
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

include hspin in
/-- **A component block collapses to the silent continuation.** Its code is
operation-free and every jump lands in the component, so every leaf is
`let _ := a; br spin ()`. -/
theorem collapse_const :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
      Flat.opFree f = true → Flat.intoC inC f = true →
      Equiv pe Γ₀ γ (flatTm (f.collapse inC τ spin)) (spinTm spin.val) (flatTy R₂ D) := by
  have hK : ∀ {m : Nat} {γ : BoundCtx (Ty α) m}, HasType Φ Γ₀ γ (spinTm (Φ := Φ) spin.val) (flatTy R₂ D) :=
    .inr (inj_hasType n₂ R₂ spin (by rw [hspin]; exact .unit))
  intro m γ f w
  induction w with
  | @br k δ i a =>
    intro hf hi
    simp only [Flat.intoC] at hi
    split at hi
    · rename_i h
      have hcol : flatTm ((Flat.br i a.1 : Flat Φ (n + exits) k).collapse inC τ spin) =
          .let₁ (Morphism.CaseIter.embed a.1) (spinTm spin.val) := by
        simp [Flat.collapse, flatTm, routeTm, h, hi, spinTm, Morphism.CaseIter.embed]
      rw [hcol]
      exact let_spin hK (pure_embed _ hf) (Morphism.CaseIter.embed_hasType a.2.toHasType)
    · cases hi
  | @let₁ k δ A a t tail ih =>
    intro hf hi
    simp only [Flat.opFree, Bool.and_eq_true] at hf
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) A := Morphism.CaseIter.embed_hasType a.2.toHasType
    exact (Equiv.let₁ (.refl ha) (ih hf.2 hi)).trans (let_spin hK (pure_embed _ hf.1) ha)
  | @let₂ k δ A B a t tail ih =>
    intro _ hi
    simp [Flat.intoC] at hi
  | @case k δ A B e l r left right ihl ihr =>
    intro hf hi
    simp only [Flat.opFree, Bool.and_eq_true] at hf
    simp only [Flat.intoC, Bool.and_eq_true] at hi
    have he : HasType Φ Γ₀ δ (Morphism.CaseIter.embed e.1) (Silmaril.coprod A B) :=
      Morphism.CaseIter.embed_hasType e.2.toHasType
    exact (Equiv.case (.refl he) (ihl hf.1.2 hi.1) (ihr hf.2 hi.2)).trans (case_spin hK (pure_embed _ hf.1.1) he)

section Main

variable {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}

include hτ hspin in
/-- The uniformity square of the state quotient, at any context. -/
theorem collapse_square (hC : ClosedSilent g inC) (w : Witness g BoundCtx.nil R D)
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (hblock : ∀ k, inC k = false → g₂.block (τ k) = (g.block k).collapse inC τ spin)
    (hspinBlock : g₂.block spin = .br (Fin.castAdd exits spin) .unit)
    {m : Nat} {β : BoundCtx (Ty α) m} :
    Equiv pe Γ₀ (β.snoc S)
      (.case (caseTree (m := m) n fun k => flatTm (g.block k)) (.inl (.bv 0))
        (.inr (ITm.underBinder (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin)))))
      (ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin))) (flatTy R₂ D) := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hb := caseTree_hasType (β := β) n R _ hB
  have hb₂₀ := caseTree_hasType (β := BoundCtx.nil) (m := 0) n₂ R₂ _ hB₂
  have hBh := qBranch_hasType (Φ := Φ) inC τ spin hτ hspin
  have hh : HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin)) S₂ :=
    caseTree_hasType n R _ hBh
  have hp : Pure pe (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin)) :=
    caseTree_pure n _ (qBranch_pure inC τ spin)
  have hl : HasType Φ Γ₀ ((β.snoc S).snoc PB) (.inl (.bv 0) : ITm Empty Φ (m + 2)) (flatTy R₂ D) := .inl .bv
  have hr : HasType Φ Γ₀ ((β.snoc S).snoc S)
      (.inr (ITm.underBinder (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin))))
      (flatTy R₂ D) := .inr hh.underBinder
  have eL₁ := Equiv.bindCase (pureEff := pe) hb hl hr
  have hpost : (ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (m + 2)))
      (ITm.underBinder (.inr (ITm.underBinder
        (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin))))) :
        ITm Empty Φ (m + 2)) = pl (.bv 0) (qPost (Φ := Φ) inC τ spin) := by
    rw [pl_qPost inC τ spin]
    show ITm.case _ _ (.inr (ITm.underBinder (ITm.underBinder (caseTree n _)))) = _
    rw [underBinder_caseTree, underBinder_caseTree]
    rfl
  rw [hpost] at eL₁
  have eL₂ := let_caseTree (pe := pe) (qPost_hasType inC τ spin hτ hspin) n R _ hB (β := β)
  have eL₃ := caseTree_congr (pe := pe) (β := β) n R _ _
    (fun k => collapse_post (pe := pe) inC τ spin hτ hspin (w.block k))
  have hub : ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) =
      pl (.bv 0 : ITm Empty Φ (m + 2)) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)) := by
    rw [underBinder_caseTree, pl_caseTree]
  have eR₁ := Equiv.letBeta (pureEff := pe) hp hh (pl_hasType (.bv (ι := 0)) hb₂₀)
  have hinst : ITm.instantiate (pl (.bv 0 : ITm Empty Φ (m + 2))
      (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)))
      (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin)) =
      ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin)) := by rw [hub]
  rw [hinst] at eR₁
  have eR₂ := let_caseTree (pe := pe) hb₂₀ n R _ hBh (β := β)
  have eR₃ := caseTree_congr (pe := pe) (β := β) (T := flatTy R₂ D) n R
    (fun k => .let₁ (qBranch (Φ := Φ) inC τ spin k) (pl (.bv 0) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k))))
    (fun k => flatTm ((g.block k).collapse inC τ spin)) (fun k => by
      by_cases hc : inC k = true
      · have hK : ∀ {m : Nat} {γ : BoundCtx (Ty α) m}, HasType Φ Γ₀ γ (spinTm (Φ := Φ) spin.val) (flatTy R₂ D) :=
          .inr (inj_hasType n₂ R₂ spin (by rw [hspin]; exact .unit))
        simp only [qBranch, hc, ↓reduceIte]
        rw [pl_caseTree]
        have e₁ := let_inj_caseTree (pe := pe) n₂ R₂ _ hB₂ spin
          (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (v := .unit) (by rw [hspin]; exact .unit)
        have hsp : flatTm (g₂.block spin) = spinTm spin.val := by
          rw [hspinBlock]
          simp [flatTm, routeTm, spinTm, Morphism.CaseIter.embed]
        rw [hsp, show pl (.bv 0 : ITm Empty Φ 2) (spinTm (Φ := Φ) (m := 1) spin.val) = spinTm spin.val from
          bsubst_spinTm _ _] at e₁
        have e₂ := let_spin (pe := pe) hK .unit (.unit : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
          .unit Silmaril.unit)
        have e₃ := collapse_const (pe := pe) inC τ spin hspin (w.block k) (hC.silent k hc) (hC.closed k hc)
        exact e₁.trans (e₂.trans e₃.symm)
      · simp only [Bool.not_eq_true] at hc
        simp only [qBranch, hc, Bool.false_eq_true, ↓reduceIte]
        have e₁ := let_inj_caseTree (pe := pe) n₂ R₂ _ hB₂ (τ k)
          (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (v := .bv 0) (by rw [hτ k hc]; exact .bv)
        rw [← pl_caseTree (m := 1)] at e₁
        have hbk : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc (R k))
            (pl (.bv 0) (flatTm (g₂.block (τ k)))) (flatTy R₂ D) := by
          have hk := hB₂ (τ k)
          rw [hτ k hc] at hk
          exact pl_hasType .bv hk
        have e₂ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0)) hbk
        have hi₂ : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (flatTm (g₂.block (τ k)))) (.bv 0) =
            flatTm ((g.block k).collapse inC τ spin) := by
          simp only [ITm.instantiate, bsubst_pl]
          rw [show (ITm.bsubst (Fin.cases (.bv 0) fun i => .bv i) (.bv 0 : ITm Empty Φ 2) : ITm Empty Φ 1) = .bv 0 from rfl,
            LetIter.LocallyNameless.Regroup.pl_bv_zero, hblock k hc]
        rw [hi₂] at e₂
        exact e₁.trans e₂)
  exact eL₁.trans (eL₂.trans (eL₃.trans (eR₃.symm.trans (eR₂.symm.trans eR₁))))

include hτ hspin in
/-- **Collapsing a closed silent component is a derivable equivalence.**
Rows outside the component are relabeled by `τ`. The component's packed
states go to the canonical silent self-loop `spin`. Uniformity runs along
the pure state quotient `qTm`. -/
theorem collapse_equiv (hC : ClosedSilent g inC) (w : Witness g BoundCtx.nil R D)
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (hblock : ∀ k, inC k = false → g₂.block (τ k) = (g.block k).collapse inC τ spin)
    (hspinBlock : g₂.block spin = .br (Fin.castAdd exits spin) .unit)
    (hentry : g₂.entry = g.entry.collapse inC τ spin) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm g₂ R₂) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hF := flatTm_hasType' w.entry
  have hBh := qBranch_hasType (Φ := Φ) inC τ spin hτ hspin
  have hH : ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n (qBranch (Φ := Φ) inC τ spin)) S₂ :=
    caseTree_hasType n R _ hBh
  have hC₂ : ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc S₂) (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) (flatTy R₂ D) :=
    caseTree_hasType n₂ R₂ _ hB₂
  -- the small side
  have U := Equiv.uniformity (pureEff := pe) (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S)
    (.bv (ι := 0)) hH (caseTree_pure n _ (qBranch_pure inC τ spin)) (caseTree_hasType n R _ hB) hC₂
    (collapse_square (pe := pe) inC τ spin hτ hspin hC w w₂ hblock hspinBlock (m := 1))
  have eβ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0))
    (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S))
  rw [show ITm.instantiate (caseTree (m := 1) n (qBranch (Φ := Φ) inC τ spin))
      (.bv 0) = caseTree (m := 0) n (qBranch (Φ := Φ) inC τ spin) from
      bsubst_caseTree n _ _ rfl] at eβ
  have eS : Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.case (flatTm g.entry) (.bv 0) (.iter (caseTree (m := 0) n (qBranch (Φ := Φ) inC τ spin))
        (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)))) PB := by
    rw [graphTm_loopK]
    exact .case (.refl hF) (.refl .bv) (U.trans (.iter eβ (.refl hC₂)))
  have eB := Equiv.bindCase (pureEff := pe) hF (.bv (ι := 0)) (.iter hH hC₂)
  have hu : ITm.underBinder (.iter (caseTree (m := 0) n (qBranch (Φ := Φ) inC τ spin))
      (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)) : ITm Empty Φ 1) =
      .iter (caseTree (m := 1) n (qBranch (Φ := Φ) inC τ spin))
        (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k)) := by
    simp only [ITm.underBinder, ITm.rename]
    rw [rename_caseTree n _ _ rfl, rename_caseTree n₂ _ _ rfl]
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ 1) = .bv 0 from rfl, hu] at eB
  -- the big side
  have eE := collapse_post (pe := pe) inC τ spin hτ hspin w.entry
  rw [← hentry] at eE
  have e₁ : Equiv pe Γ₀ BoundCtx.nil (graphTm g₂ R₂)
      (.case (.let₁ (flatTm g.entry) (pl (.bv 0) (qPost (Φ := Φ) inC τ spin))) (.bv 0)
        (loopK (fun k => flatTm (g₂.block k)) 0)) PB := by
    rw [graphTm_loopK]
    exact .case eE.symm (.refl .bv) (.refl (loopK_hasType _ hB₂))
  have e₂ := case_let_loop (pe := pe) _ hB₂ hF (pl_hasType
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (qPost_hasType (D := D) inC τ spin hτ hspin))
  rw [pl_qPost inC τ spin] at e₂ e₁
  have e₃ := case_case_loop (pe := pe) _ hB₂ (A := PB) (A' := S)
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)).snoc PB)
      (.inl (.bv 0)) (flatTy R₂ D))
    (.inr (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D))))
  have e₄ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc PB)
      (.case (.inl (.bv 0)) (.bv 0) (loopK (fun k => flatTm (g₂.block k)) 2)) (.bv 0) PB :=
    (Equiv.caseBetaL (.bv (ι := 0)) .bv (loopK_hasType _ hB₂)).trans (Equiv.letEta .bv)
  have e₅ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc S)
      (.case (.inr (caseTree (m := 1) n (qBranch (Φ := Φ) inC τ spin))) (.bv 0)
        (loopK (fun k => flatTm (g₂.block k)) 2))
      (.iter (caseTree (m := 1) n (qBranch (Φ := Φ) inC τ spin))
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

end Collapse

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
