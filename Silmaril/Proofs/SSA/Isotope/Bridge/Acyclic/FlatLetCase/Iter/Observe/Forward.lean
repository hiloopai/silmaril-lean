module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent

/-! # Proofs: inlining a row at every jump -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

section Arms

variable {T₁ T₂ T : Ty α} {L Rr : ITm Empty Φ 1}
  (hL : HasType Φ (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T₁) L T)
  (hR : HasType Φ (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T₂) Rr T)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_case_pl {m : Nat} :
    ITm.underBinder (.case (.bv 0) (pl (.bv 0) L) (pl (.bv 0) Rr) : ITm Empty Φ (m + 1)) =
      (.case (.bv 0) (pl (.bv 0) L) (pl (.bv 0) Rr) : ITm Empty Φ (m + 2)) := by
  simp only [ITm.underBinder, ITm.rename, rename_pl]
  rfl

include hL hR in
theorem case_let_pl {m : Nat} {γ : BoundCtx (Ty α) m} {A : Ty α} {a : ITm Empty Φ m} {X : ITm Empty Φ (m + 1)}
    (ha : HasType Φ Γ₀ γ a A) (hX : HasType Φ Γ₀ (γ.snoc A) X (Silmaril.coprod T₁ T₂)) :
    Equiv pe Γ₀ γ (.case (.let₁ a X) (pl (.bv 0) L) (pl (.bv 0) Rr))
      (.let₁ a (.case X (pl (.bv 0) L) (pl (.bv 0) Rr))) T := by
  have e₁ := Equiv.bindCase (pureEff := pe) (.let₁ ha hX) (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
  rw [underBinder_pl, underBinder_pl] at e₁
  have hc : HasType Φ Γ₀ (γ.snoc (Silmaril.coprod T₁ T₂)) (.case (.bv 0) (pl (.bv 0) L) (pl (.bv 0) Rr) :
      ITm Empty Φ (m + 1)) T := .case .bv (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
  have e₂ := Equiv.bindLet (pureEff := pe) ha hX hc
  rw [underBinder_case_pl] at e₂
  have e₃ := Equiv.bindCase (pureEff := pe) hX (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
  rw [underBinder_pl, underBinder_pl] at e₃
  exact e₁.trans (e₂.trans (.let₁ (.refl ha) e₃.symm))

include hL hR in
theorem case_let₂_pl {m : Nat} {γ : BoundCtx (Ty α) m} {A A' : Ty α} {a : ITm Empty Φ m}
    {X : ITm Empty Φ (m + 2)} (ha : HasType Φ Γ₀ γ a (Silmaril.product A A'))
    (hX : HasType Φ Γ₀ ((γ.snoc A).snoc A') X (Silmaril.coprod T₁ T₂)) :
    Equiv pe Γ₀ γ (.case (.let₂ a X) (pl (.bv 0) L) (pl (.bv 0) Rr))
      (.let₂ a (.case X (pl (.bv 0) L) (pl (.bv 0) Rr))) T := by
  have e₁ := Equiv.bindCase (pureEff := pe) (.let₂ ha hX) (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
  rw [underBinder_pl, underBinder_pl] at e₁
  have hc : HasType Φ Γ₀ (γ.snoc (Silmaril.coprod T₁ T₂)) (.case (.bv 0) (pl (.bv 0) L) (pl (.bv 0) Rr) :
      ITm Empty Φ (m + 1)) T := .case .bv (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
  have e₂ := Equiv.bindLetPair (pureEff := pe) ha hX hc
  rw [underBinder_case_pl, underBinder_case_pl] at e₂
  have e₃ := Equiv.bindCase (pureEff := pe) hX (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
  rw [underBinder_pl, underBinder_pl] at e₃
  exact e₁.trans (e₂.trans (.let₂ (.refl ha) e₃.symm))

include hL hR in
theorem case_case_pl {m : Nat} {γ : BoundCtx (Ty α) m} {A A' : Ty α} {e : ITm Empty Φ m}
    {l r : ITm Empty Φ (m + 1)} (he : HasType Φ Γ₀ γ e (Silmaril.coprod A A'))
    (hl : HasType Φ Γ₀ (γ.snoc A) l (Silmaril.coprod T₁ T₂)) (hr : HasType Φ Γ₀ (γ.snoc A') r (Silmaril.coprod T₁ T₂)) :
    Equiv pe Γ₀ γ (.case (.case e l r) (pl (.bv 0) L) (pl (.bv 0) Rr))
      (.case e (.case l (pl (.bv 0) L) (pl (.bv 0) Rr)) (.case r (pl (.bv 0) L) (pl (.bv 0) Rr))) T := by
  have e₁ := case_case (pe := pe) he hl hr (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
  rwa [underBinder_pl, underBinder_pl] at e₁

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_case_pl {k : Nat} (X : ITm Empty Φ 1) :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (.case X (pl (.bv 0 : ITm Empty Φ 2) L) (pl (.bv 0) Rr)) =
      .case (pl (.bv 0) X) (pl (.bv 0) L) (pl (.bv 0) Rr) := by
  simp only [pl, ITm.bsubst]
  rw [← pl, ← pl, ← pl, bsubst_pl, bsubst_pl]
  rfl

include hL hR in
/-- **A case after a case tree distributes into its branches.** -/
theorem case_caseTree : ∀ (n : Nat) (Rs : Fin n → Ty α) (H : Fin n → ITm Empty Φ 1),
    (∀ i, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Rs i)) (H i) (Silmaril.coprod T₁ T₂)) →
    ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      Equiv pe Γ₀ (β.snoc (packedExitType (List.ofFn Rs))) (.case (caseTree n H) (pl (.bv 0) L) (pl (.bv 0) Rr))
        (caseTree n fun i => .case (H i) (pl (.bv 0) L) (pl (.bv 0) Rr)) T
  | 0, Rs, H, hH, m, β => by
    have h₁ : HasType Φ Γ₀ (β.snoc (packedExitType (List.ofFn Rs)))
        (.case (caseTree 0 H) (pl (.bv 0) L) (pl (.bv 0) Rr)) T :=
      .case (caseTree_hasType 0 Rs H hH) (pl_hasType (.bv (ι := 0)) hL) (pl_hasType (.bv (ι := 0)) hR)
    exact empty_equiv h₁ (.abort .bv)
  | n + 1, Rs, H, hH, m, β => by
    rw [packed_succ]
    have e := case_case_pl (pe := pe) hL hR (γ := β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs))) (A := Rs 0)
      (A' := tailTy Rs) (.bv (ι := 0)) (pl_hasType (.bv (ι := 0)) (hH 0))
      (caseTree_hasType (β := β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs))) n _ _ (fun i => hH i.succ))
    have ih := case_caseTree n (fun i => Rs i.succ) (fun i => H i.succ) (fun i => hH i.succ)
      (β := β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs)))
    refine e.trans ?_
    simp only [caseTree]
    rw [pl_case_pl]
    exact .case (.refl .bv) (.refl (.case (pl_hasType (.bv (ι := 0)) (hH 0)) (pl_hasType (.bv (ι := 0)) hL)
      (pl_hasType (.bv (ι := 0)) hR))) ih

end Arms

section Route

variable {n exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} (j : Fin n)

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)

/-- **The route map at row `j`**: continue at `t ≠ j`, run `X` at `j`. -/
def route (X : ITm Empty Φ 1) : ITm Empty Φ 1 :=
  caseTree n fun t => if t = j then X else .inr (Positional.Iter.inj t.val (.bv 0))

omit [HasEff Φ ε] in
theorem routeB_hasType {X : ITm Empty Φ 1}
    (hX : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) X (flatTy R D)) (t : Fin n) :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R t))
      (if t = j then X else .inr (Positional.Iter.inj t.val (.bv 0))) (flatTy R D) := by
  by_cases h : t = j
  · subst h; simpa using hX
  · have hi : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R t))
        (.inr (Positional.Iter.inj t.val (.bv 0))) (flatTy R D) := .inr (inj_hasType n R t .bv)
    simpa [h] using hi

omit [HasEff Φ ε] in
theorem route_hasType {X : ITm Empty Φ 1}
    (hX : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) X (flatTy R D)) {m : Nat}
    {β : BoundCtx (Ty α) m} : HasType Φ Γ₀ (β.snoc S) (caseTree n fun t =>
      if t = j then X else .inr (Positional.Iter.inj t.val (.bv 0))) (flatTy R D) :=
  caseTree_hasType n R _ (routeB_hasType j hX)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_inl_bv {k : Nat} : pl (.bv 0 : ITm Empty Φ (k + 1)) (.inl (.bv 0) : ITm Empty Φ 1) = .inl (.bv 0) := rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_route {k : Nat} (X : ITm Empty Φ 1) :
    pl (.bv 0 : ITm Empty Φ (k + 1)) (route (Φ := Φ) (n := n) j X) =
      caseTree n fun t => if t = j then X else .inr (Positional.Iter.inj t.val (.bv 0)) :=
  pl_caseTree n _

variable {X : ITm Empty Φ 1}
  (hX : HasType Φ (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) X (flatTy R D))

include hX in
/-- A jump to `t ≠ j` passes through the route unchanged. -/
theorem route_other {m : Nat} {γ : BoundCtx (Ty α) m} (t : Fin n) (ht : t ≠ j) {v : ITm Empty Φ m}
    (hv : HasType Φ Γ₀ γ v (R t)) :
    Equiv pe Γ₀ γ (.case (.inr (Positional.Iter.inj t.val v)) (.inl (.bv 0))
      (caseTree n fun t => if t = j then X else .inr (Positional.Iter.inj t.val (.bv 0))))
      (.inr (Positional.Iter.inj t.val v)) (flatTy R D) := by
  have hx := inj_hasType n R t hv
  have e₁ := Equiv.caseBetaR (pureEff := pe) hx (.inl (.bv (ι := 0)) : HasType Φ Γ₀ (γ.snoc PB) (.inl (.bv 0))
    (flatTy R D)) (route_hasType j hX)
  have e₂ := let_inj_caseTree (pe := pe) (T := flatTy R D) n R
    (fun t => if t = j then X else .inr (Positional.Iter.inj t.val (.bv 0))) (routeB_hasType j hX) t hv
  simp only [ht, ↓reduceIte] at e₂
  have hb : HasType Φ Γ₀ (γ.snoc (R t)) (Positional.Iter.inj t.val (.bv 0 : ITm Empty Φ (m + 1))) S :=
    inj_hasType n R t .bv
  have e₃ := let_inr_comm (pe := pe) (A := PB) hv hb
  have e₄ := let_inj (pe := pe) hv n R t rfl
  rw [show pl (.bv 0 : ITm Empty Φ (m + 1)) (.inr (Positional.Iter.inj t.val (.bv 0)) : ITm Empty Φ 1) =
    .inr (pl (.bv 0) (Positional.Iter.inj t.val (.bv 0))) from rfl, pl_inj_bv] at e₂
  exact e₁.trans (e₂.trans (e₃.trans (.inr e₄)))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Compile flat code with every jump to `j` replaced by `X`. -/
def flatTmJ (X : ITm Empty Φ 1) : {m : Nat} → Flat Φ (n + exits) m → ITm Empty Φ m
  | _, .br i a => if i.val = j.val then .let₁ (Morphism.CaseIter.embed a) (pl (.bv 0) X)
      else routeTm i (Morphism.CaseIter.embed a)
  | _, .let₁ a t => .let₁ (Morphism.CaseIter.embed a) (flatTmJ X t)
  | _, .let₂ a t => .let₂ (Morphism.CaseIter.embed a) (flatTmJ X t)
  | _, .case e l r => .case (Morphism.CaseIter.embed e) (flatTmJ X l) (flatTmJ X r)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem flatTmJ_inline (K : Flat Φ (n + exits) 1) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), flatTmJ j (flatTm K) f = flatTm (Flat.inlineRow j K f)
  | _, .br i a => by
    by_cases h : i.val = j.val
    · simp only [flatTmJ, h, ↓reduceIte, Flat.inlineRow, flatTm]
      rw [flatTm_newest]
    · simp [flatTmJ, h, Flat.inlineRow, flatTm]
  | _, .let₁ a t => by simp only [flatTmJ, Flat.inlineRow, flatTm, flatTmJ_inline K t]
  | _, .let₂ a t => by simp only [flatTmJ, Flat.inlineRow, flatTm, flatTmJ_inline K t]
  | _, .case e l r => by simp only [flatTmJ, Flat.inlineRow, flatTm, flatTmJ_inline K l, flatTmJ_inline K r]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem flatTmJ_noTarget (X : ITm Empty Φ 1) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), j ∉ targets f → flatTmJ j X f = flatTm f
  | _, .br i a, h => by
    have hj : i.val ≠ j.val := fun e => h (by
      simp only [targets]
      rw [show i = Fin.castAdd exits j from Fin.ext e, Fin.addCases_left]
      simp)
    simp [flatTmJ, hj, flatTm]
  | _, .let₁ a t, h => by simp only [flatTmJ, flatTm, flatTmJ_noTarget X t h]
  | _, .let₂ a t, h => by simp only [flatTmJ, flatTm, flatTmJ_noTarget X t h]
  | _, .case e l r, h => by
    simp only [targets, List.mem_append, not_or] at h
    simp only [flatTmJ, flatTm, flatTmJ_noTarget X l h.1, flatTmJ_noTarget X r h.2]

include hX in
omit [HasEff Φ ε] in
theorem flatTmJ_hasType : ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m},
    Body Φ (append R D) γ f → HasType Φ Γ₀ γ (flatTmJ j X f) (flatTy R D)
  | _, γ, _, .br i a => by
    by_cases h : i.val = j.val
    · simp only [flatTmJ, h, ↓reduceIte]
      have ha := Morphism.CaseIter.embed_hasType a.2.toHasType
      have e : append R D i = R j := by rw [show i = Fin.castAdd exits j from Fin.ext h, SSA.FiniteSum.append_left]
      have ha' : HasType Φ Γ₀ γ (Morphism.CaseIter.embed a.1) (R j) := by rw [← e]; exact ha
      exact .let₁ ha' (pl_hasType (.bv (ι := 0)) hX)
    · simp only [flatTmJ, h, ↓reduceIte]
      exact flatTm_hasType' (Body.br (L := append R D) (γ := γ) i a)
  | _, _, _, .let₁ a t => .let₁ (Morphism.CaseIter.embed_hasType a.2.toHasType) (flatTmJ_hasType t)
  | _, _, _, .let₂ a t => .let₂ (Morphism.CaseIter.embed_hasType a.2.toHasType) (flatTmJ_hasType t)
  | _, _, _, .case e l r =>
    .case (Morphism.CaseIter.embed_hasType e.2.toHasType) (flatTmJ_hasType l) (flatTmJ_hasType r)

include hX in
/-- **Routing a block's result.** The route map applied to a block's
compiled result is the block with every jump to `j` replaced by `X`. -/
theorem route_block : ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
    Equiv pe Γ₀ γ (.case (flatTm f) (pl (.bv 0) (.inl (.bv 0))) (pl (.bv 0) (route j X))) (flatTmJ j X f)
      (flatTy R D) := by
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc PB) (.inl (.bv 0) : ITm Empty Φ 1) (flatTy R D) :=
    .inl .bv
  have hR : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (route (Φ := Φ) j X) (flatTy R D) :=
    route_hasType j hX
  intro m γ f wf
  induction wf with
  | @br k δ i a =>
    rw [pl_inl_bv, pl_route]
    have ha := Morphism.CaseIter.embed_hasType a.2.toHasType
    by_cases hi : i.val < n
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, hi]
      have ht : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R ⟨i.val, hi⟩) := by
        rw [← SSA.FiniteSum.append_left R D ⟨i.val, hi⟩]
        exact ha
      rw [hroute]
      by_cases hj : i.val = j.val
      · have hjt : (⟨i.val, hi⟩ : Fin n) = j := Fin.ext hj
        simp only [flatTmJ, hj, ↓reduceIte]
        have ht' : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R j) := hjt ▸ ht
        have hx := inj_hasType n R j ht'
        have e₁ := Equiv.caseBetaR (pureEff := pe) hx (.inl (.bv (ι := 0)) : HasType Φ Γ₀ (δ.snoc PB) (.inl (.bv 0))
          (flatTy R D)) (route_hasType j hX)
        have e₂ := let_inj_caseTree (pe := pe) (T := flatTy R D) n R
          (fun t => if t = j then X else .inr (Positional.Iter.inj t.val (.bv 0))) (routeB_hasType j hX) j ht'
        simp only [↓reduceIte] at e₂
        exact e₁.trans e₂
      · simp only [flatTmJ, hj, ↓reduceIte]
        rw [← show flatTm (.br i a.1 : Flat Φ (n + exits) k) = routeTm i (Morphism.CaseIter.embed a.1) from rfl,
          hroute]
        exact route_other (pe := pe) j hX ⟨i.val, hi⟩ (fun e => hj (by rw [← e])) ht
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inl (Positional.Iter.inj (i.val - n) (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, hi]
      have hj : i.val ≠ j.val := fun e => hi (e ▸ j.isLt)
      simp only [flatTmJ, hj, ↓reduceIte]
      rw [← show flatTm (.br i a.1 : Flat Φ (n + exits) k) = routeTm i (Morphism.CaseIter.embed a.1) from rfl, hroute]
      have hX₀ := flatTm_hasType' (Body.br (L := append R D) (γ := δ) i a)
      rw [hroute] at hX₀
      cases hX₀ with
      | inl hY =>
        exact (Equiv.caseBetaL hY (.inl .bv) (route_hasType j hX)).trans (let_inl hY)
  | @let₁ k δ A a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) A := Morphism.CaseIter.embed_hasType a.2.toHasType
    exact (case_let_pl (pe := pe) hL hR ha (flatTm_hasType' tail)).trans (.let₁ (.refl ha) ih)
  | @let₂ k δ A A' a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (Silmaril.product A A') :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    exact (case_let₂_pl (pe := pe) hL hR ha (flatTm_hasType' tail)).trans (.let₂ (.refl ha) ih)
  | @case k δ A A' e l r left right ihl ihr =>
    have he : HasType Φ Γ₀ δ (Morphism.CaseIter.embed e.1) (Silmaril.coprod A A') :=
      Morphism.CaseIter.embed_hasType e.2.toHasType
    exact (case_case_pl (pe := pe) hL hR he (flatTm_hasType' left) (flatTm_hasType' right)).trans
      (.case (.refl he) ihl ihr)

end Route

section Eta

/-- `inr` commutes out of a case. -/
theorem inr_case {m : Nat} {γ : BoundCtx (Ty α) m} {A A' T T' : Ty α} {e : ITm Empty Φ m} {x y : ITm Empty Φ (m + 1)}
    (he : HasType Φ Γ₀ γ e (Silmaril.coprod A A')) (hx : HasType Φ Γ₀ (γ.snoc A) x T)
    (hy : HasType Φ Γ₀ (γ.snoc A') y T) :
    Equiv pe Γ₀ γ (.case e (.inr x) (.inr y)) (.inr (.case e x y)) (Silmaril.coprod T' T) := by
  have e₁ := Equiv.bindLetCase (pureEff := pe) he hx hy (.inr (A := T') (.bv (ι := 0)))
  rw [show ITm.underBinder (.inr (.bv 0) : ITm Empty Φ (m + 1)) = .inr (.bv 0) from rfl] at e₁
  have e₂ := let_inr (pe := pe) (A := T') (.case he hx hy)
  exact (Equiv.case (.refl he) (let_inr (A := T') hx).symm (let_inr (A := T') hy).symm).trans (e₁.symm.trans e₂)

/-- `inr` commutes out of a case tree. -/
theorem caseTree_inr {T T' : Ty α} : ∀ (n : Nat) (Rs : Fin n → Ty α) (H : Fin n → ITm Empty Φ 1),
    (∀ i, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Rs i)) (H i) T) →
    ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      Equiv pe Γ₀ (β.snoc (packedExitType (List.ofFn Rs))) (caseTree n fun i => .inr (H i))
        (.inr (caseTree n H)) (Silmaril.coprod T' T)
  | 0, Rs, H, hH, m, β => empty_equiv (.abort .bv) (.inr (.abort .bv))
  | n + 1, Rs, H, hH, m, β => by
    rw [packed_succ]
    have ih := caseTree_inr (T' := T') n (fun i => Rs i.succ) (fun i => H i.succ) (fun i => hH i.succ)
      (β := β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs)))
    simp only [caseTree]
    have e := inr_case (pe := pe) (T' := T') (γ := β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs))) (A := Rs 0)
      (A' := tailTy Rs) (.bv (ι := 0)) (pl_hasType (.bv (ι := 0)) (hH 0))
      (caseTree_hasType n _ _ (fun i => hH i.succ))
    exact (Equiv.case (.refl .bv) (.refl (.inr (pl_hasType (.bv (ι := 0)) (hH 0)))) ih).trans e

/-- **Packed-sum eta**: the case tree of the injections is the identity. -/
theorem caseTree_inj_eta : ∀ (n : Nat) (Rs : Fin n → Ty α) {m : Nat} {β : BoundCtx (Ty α) m},
    Equiv pe Γ₀ (β.snoc (packedExitType (List.ofFn Rs)))
      (caseTree n fun i => Positional.Iter.inj i.val (.bv 0 : ITm Empty Φ 1)) (.bv 0) (packedExitType (List.ofFn Rs))
  | 0, Rs, m, β => empty_equiv (caseTree_hasType 0 Rs _ (fun i => i.elim0)) .bv
  | n + 1, Rs, m, β => by
    rw [packed_succ]
    have hI : ∀ i : Fin n, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Rs i.succ))
        (Positional.Iter.inj i.val (.bv 0)) (tailTy Rs) := fun i => inj_hasType n (fun i => Rs i.succ) i .bv
    have e₁ := caseTree_inr (pe := pe) (T' := Rs 0) n (fun i => Rs i.succ) (fun i => Positional.Iter.inj i.val (.bv 0))
      hI (β := β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs)))
    have ih := caseTree_inj_eta n (fun i => Rs i.succ) (β := β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs)))
    simp only [caseTree]
    rw [show pl (.bv 0 : ITm Empty Φ (m + 2)) (Positional.Iter.inj (0 : Fin (n + 1)).val (.bv 0)) = .inl (.bv 0)
      from rfl]
    have hl : HasType Φ Γ₀ ((β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs))).snoc (Rs 0)) (.inl (.bv 0))
        (Silmaril.coprod (Rs 0) (tailTy Rs)) := .inl .bv
    have he : HasType Φ Γ₀ (β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs))) (.bv 0)
        (Silmaril.coprod (Rs 0) (tailTy Rs)) := .bv
    have c : Equiv pe Γ₀ (β.snoc (Silmaril.coprod (Rs 0) (tailTy Rs)))
        (.case (.bv 0) (.inl (.bv 0)) (caseTree n fun i => Positional.Iter.inj (i.succ : Fin (n + 1)).val (.bv 0)))
        (.case (.bv 0) (.inl (.bv 0)) (.inr (.bv 0))) (Silmaril.coprod (Rs 0) (tailTy Rs)) :=
      .case (.refl he) (.refl hl) (e₁.trans (.inr ih))
    exact c.trans (Equiv.caseEta he)

end Eta

section Split

variable {n exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} (j : Fin n)

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)

/-- **Split a continuing state**: row `j` re-enters the inner loop, every
other row leaves it. -/
def splitB (t : Fin n) : ITm Empty Φ 1 :=
  if t = j then .inr (Positional.Iter.inj j.val (.bv 0)) else .inl (.inr (Positional.Iter.inj t.val (.bv 0)))

omit [HasEff Φ ε] in
theorem splitB_hasType (t : Fin n) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R t)) (splitB (Φ := Φ) j t)
    (Silmaril.coprod (flatTy R D) S) := by
  unfold splitB
  by_cases h : t = j
  · subst h; simpa using (.inr (inj_hasType n R t .bv) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R t))
      (.inr (Positional.Iter.inj t.val (.bv 0))) (Silmaril.coprod (flatTy R D) S))
  · simpa [h] using (.inl (.inr (inj_hasType n R t .bv)) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R t))
      (.inl (.inr (Positional.Iter.inj t.val (.bv 0)))) (Silmaril.coprod (flatTy R D) S))

/-- The inner loop's body at row `k`: run the block, then split. -/
def gRow (B : Fin n → ITm Empty Φ 1) (k : Fin n) : ITm Empty Φ 1 :=
  .case (B k) (pl (.bv 0) (.inl (.inl (.bv 0)))) (pl (.bv 0) (caseTree (m := 0) n (splitB j)))

variable {B : Fin n → ITm Empty Φ 1}
  (hB : ∀ k, HasType Φ (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (B k)
    (flatTy R D))

include hB in
omit [HasEff Φ ε] in
theorem gRow_hasType (k : Fin n) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (gRow j B k)
    (Silmaril.coprod (flatTy R D) S) :=
  .case (hB k) (pl_hasType .bv (.inl (.inl .bv))) (pl_hasType .bv (caseTree_hasType n R _ (splitB_hasType j)))

omit [HasEff Φ ε] in
theorem plL_hasType {k : Nat} {γ : BoundCtx (Ty α) k} :
    HasType Φ Γ₀ (γ.snoc (flatTy R D)) (pl (.bv 0) (.bv 0 : ITm Empty Φ 1)) (flatTy R D) :=
  pl_hasType (.bv (ι := 0)) .bv

omit [HasEff Φ ε] in
theorem plR_hasType {k : Nat} {γ : BoundCtx (Ty α) k} :
    HasType Φ Γ₀ (γ.snoc S) (pl (.bv 0) (.inr (.bv 0) : ITm Empty Φ 1)) (flatTy R D) :=
  pl_hasType (.bv (ι := 0)) (.inr .bv)

/-- The split collapses when the inner loop is left at once. -/
theorem split_collapse {m : Nat} {β : BoundCtx (Ty α) m} :
    Equiv pe Γ₀ (β.snoc S) (.case (caseTree n (splitB (Φ := Φ) j)) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (.inr (.bv 0))))
      (.inr (.bv 0)) (flatTy R D) := by
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0 : ITm Empty Φ 1) (flatTy R D) :=
    .bv
  have hR : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (.inr (.bv 0) : ITm Empty Φ 1) (flatTy R D) :=
    .inr .bv
  have e₁ := case_caseTree (pe := pe) hL hR n R (splitB j) (splitB_hasType j) (β := β)
  have e₂ := caseTree_congr (pe := pe) (β := β) n R
    (fun t => .case (splitB (Φ := Φ) j t) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (.inr (.bv 0))))
    (fun t => .inr (Positional.Iter.inj t.val (.bv 0))) (fun t => by
    show Equiv _ _ _ (.case (splitB j t) _ _) _ _
    by_cases h : t = j
    · simp only [splitB, h, ↓reduceIte]
      have hx : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (Positional.Iter.inj j.val (.bv 0)) S :=
        inj_hasType n R j .bv
      exact (Equiv.caseBetaR (pureEff := pe) (A := flatTy R D) hx plL_hasType plR_hasType).trans
        (let_inr (pe := pe) (A := PB) hx)
    · simp only [splitB, h, ↓reduceIte]
      have hx : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R t))
          (.inr (Positional.Iter.inj t.val (.bv 0))) (flatTy R D) := .inr (inj_hasType n R t .bv)
      exact (Equiv.caseBetaL (pureEff := pe) (B := S) hx plL_hasType plR_hasType).trans (Equiv.letEta hx))
  have e₃ := caseTree_inr (pe := pe) (T' := PB) n R (fun t => Positional.Iter.inj t.val (.bv 0 : ITm Empty Φ 1))
    (fun t => inj_hasType n R t .bv) (β := β)
  exact e₁.trans (e₂.trans (e₃.trans (.inr (caseTree_inj_eta n R))))

include hB in
/-- The split body collapses row by row. -/
theorem gRow_collapse (k : Fin n) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.case (gRow j B k) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (.inr (.bv 0)))) (B k) (flatTy R D) := by
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0 : ITm Empty Φ 1) (flatTy R D) :=
    .bv
  have hR : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (.inr (.bv 0) : ITm Empty Φ 1) (flatTy R D) :=
    .inr .bv
  have hl₀ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc PB) (pl (.bv 0) (.inl (.inl (.bv 0))) :
      ITm Empty Φ 2) (Silmaril.coprod (flatTy R D) S) := .inl (.inl .bv)
  have hs₀ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc S)
      (pl (.bv 0) (caseTree (m := 0) n (splitB j)) : ITm Empty Φ 2) (Silmaril.coprod (flatTy R D) S) :=
    pl_hasType (.bv (ι := 0)) (caseTree_hasType n R _ (splitB_hasType j))
  have e₁ := case_case_pl (pe := pe) hL hR (hB k) hl₀ hs₀
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc PB) (.inl (.bv 0) : ITm Empty Φ 2)
      (flatTy R D) := .inl .bv
  have e₂ : Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc PB)
      (.case (pl (.bv 0) (.inl (.inl (.bv 0)))) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (.inr (.bv 0))))
      (.inl (.bv 0)) (flatTy R D) :=
    (Equiv.caseBetaL (pureEff := pe) (B := S) hl plL_hasType plR_hasType).trans (Equiv.letEta (pureEff := pe) hl)
  have e₃ : Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc S)
      (.case (pl (.bv 0) (caseTree (m := 0) n (splitB (Φ := Φ) j))) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (.inr (.bv 0))))
      (.inr (.bv 0)) (flatTy R D) := by
    rw [pl_caseTree]
    exact split_collapse (pe := pe) j
  exact e₁.trans ((Equiv.case (.refl (hB k)) e₂ e₃).trans (Equiv.caseEta (hB k)))

include hB in
/-- **The codiagonal split**: the loop is the nested loop with row `j`
re-entering the inner loop. -/
theorem loop_split {m : Nat} {δ : BoundCtx (Ty α) m} {a : ITm Empty Φ m} (ha : HasType Φ Γ₀ δ a S) :
    Equiv pe Γ₀ δ (.iter a (caseTree n B))
      (.iter a (.iter (.bv 0) (ITm.underBinder (caseTree n (gRow j B))))) PB := by
  have hG := caseTree_hasType (β := δ) n R _ (gRow_hasType j hB)
  have e₁ := Equiv.codiagonal (pureEff := pe) ha hG
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0 : ITm Empty Φ 1) (flatTy R D) :=
    .bv
  have hR : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (.inr (.bv 0) : ITm Empty Φ 1) (flatTy R D) :=
    .inr .bv
  have e₂ := case_caseTree (pe := pe) hL hR n R (gRow j B) (gRow_hasType j hB) (β := δ)
  have e₃ := caseTree_congr (pe := pe) (β := δ) n R _ B (gRow_collapse (pe := pe) j hB)
  exact (e₁.trans (.iter (.refl ha) (e₂.trans e₃))).symm

end Split

section Inner

variable {n exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} {g : FiniteCFG Φ n exits 0}
  (w : Witness g BoundCtx.nil R D) (j : Fin n)

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "Bg" => fun k => flatTm (g.block k)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inlineRow_noTarget (K : Flat Φ (n + exits) 1) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), j ∉ targets f → Flat.inlineRow j K f = f
  | _, .br i a, h => by
    have hj : i.val ≠ j.val := fun e => h (by
      simp only [targets]
      rw [show i = Fin.castAdd exits j from Fin.ext e, Fin.addCases_left]
      simp)
    simp [Flat.inlineRow, hj]
  | _, .let₁ a t, h => by simp only [Flat.inlineRow, inlineRow_noTarget K t h]
  | _, .let₂ a t, h => by simp only [Flat.inlineRow, inlineRow_noTarget K t h]
  | _, .case e l r, h => by
    simp only [targets, List.mem_append, not_or] at h
    simp only [Flat.inlineRow, inlineRow_noTarget K l h.1, inlineRow_noTarget K r h.2]

/-- The inner loop, read at a continuing state. -/
def innerW : ITm Empty Φ 1 := .iter (.bv 0) (caseTree (m := 1) n (gRow j fun k => flatTm (g.block k)))

/-- Its `j` branch: re-enter the inner loop at row `j`. -/
def innerX : ITm Empty Φ 1 := .let₁ (Positional.Iter.inj j.val (.bv 0)) (pl (.bv 0) (innerW (g := g) j))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_innerW {k : Nat} : pl (.bv 0 : ITm Empty Φ (k + 1)) (innerW (g := g) j) =
    .iter (.bv 0) (caseTree (m := k + 1) n (gRow j fun k => flatTm (g.block k))) := by
  simp only [innerW, pl, ITm.bsubst]
  rw [bsubst_caseTree n _ (ITm.upSub fun _ => (.bv 0 : ITm Empty Φ (k + 1))) rfl]

include w in
omit [HasEff Φ ε] in
theorem innerW_hasType : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (innerW (g := g) j) (flatTy R D) :=
  .iter .bv (caseTree_hasType n R _ (gRow_hasType j (fun k => flatTm_hasType' (w.block k))))

include w in
omit [HasEff Φ ε] in
theorem innerX_hasType : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (innerX (g := g) j) (flatTy R D) :=
  .let₁ (inj_hasType n R j .bv) (pl_hasType .bv (innerW_hasType w j))

include w in
/-- **One inner step at row `k`**: run the block, then route row `j` back
into the inner loop. -/
theorem row_step (k : Fin n) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.case (gRow j (fun k => flatTm (g.block k)) k) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j)))
      (.case (flatTm (g.block k)) (pl (.bv 0) (.inl (.bv 0))) (pl (.bv 0) (route j (innerX (g := g) j))))
      (flatTy R D) := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0 : ITm Empty Φ 1) (flatTy R D) :=
    .bv
  have hW := innerW_hasType w j
  have hl₀ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc PB) (pl (.bv 0) (.inl (.inl (.bv 0))) :
      ITm Empty Φ 2) (Silmaril.coprod (flatTy R D) S) := .inl (.inl .bv)
  have hs₀ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc S)
      (pl (.bv 0) (caseTree (m := 0) n (splitB (Φ := Φ) j)) : ITm Empty Φ 2) (Silmaril.coprod (flatTy R D) S) :=
    pl_hasType (.bv (ι := 0)) (caseTree_hasType n R _ (splitB_hasType j))
  have e₁ := case_case_pl (pe := pe) hL hW (hB k) hl₀ hs₀
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc PB) (.inl (.bv 0) : ITm Empty Φ 2)
      (flatTy R D) := .inl .bv
  have e₂ : Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc PB)
      (.case (pl (.bv 0) (.inl (.inl (.bv 0)))) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j)))
      (pl (.bv 0) (.inl (.bv 0))) (flatTy R D) :=
    (Equiv.caseBetaL (pureEff := pe) (B := S) hl plL_hasType (pl_hasType (.bv (ι := 0)) hW)).trans
      (Equiv.letEta (pureEff := pe) hl)
  have e₃ : Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc S)
      (.case (pl (.bv 0) (caseTree (m := 0) n (splitB (Φ := Φ) j))) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j)))
      (pl (.bv 0) (route j (innerX (g := g) j))) (flatTy R D) := by
    rw [pl_caseTree, pl_route]
    refine (case_caseTree (pe := pe) hL hW n R (splitB j) (splitB_hasType j)).trans
      (caseTree_congr (pe := pe) n R _ _ (fun t => ?_))
    by_cases h : t = j
    · simp only [splitB, h, ↓reduceIte]
      have hx : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (Positional.Iter.inj j.val (.bv 0)) S :=
        inj_hasType n R j .bv
      exact Equiv.caseBetaR (pureEff := pe) (A := flatTy R D) hx plL_hasType (pl_hasType (.bv (ι := 0)) hW)
    · simp only [splitB, h, ↓reduceIte]
      have hx : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R t))
          (.inr (Positional.Iter.inj t.val (.bv 0))) (flatTy R D) := .inr (inj_hasType n R t .bv)
      exact (Equiv.caseBetaL (pureEff := pe) (B := S) hx plL_hasType (pl_hasType (.bv (ι := 0)) hW)).trans
        (Equiv.letEta (pureEff := pe) hx)
  exact e₁.trans (Equiv.case (.refl (hB k)) e₂ e₃)

include w in
/-- **The inner loop re-entered at row `j` runs row `j` once and leaves.**
Row `j` never jumps to itself, so its route branch is never taken. -/
theorem innerX_equiv (hj : j ∉ targets (g.block j)) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (innerX (g := g) j) (flatTm (g.block j))
      (flatTy R D) := by
  unfold innerX
  rw [pl_innerW]
  have hB := fun k => flatTm_hasType' (w.block k)
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0 : ITm Empty Φ 1) (flatTy R D) :=
    .bv
  have hW := innerW_hasType w j
  have hx : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) (Positional.Iter.inj j.val (.bv 0)) S :=
    inj_hasType n R j .bv
  have hC := caseTree_hasType (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)) n R _ (gRow_hasType j hB)
  have e₁ := Equiv.iterBind (pureEff := pe) hx hC
  rw [underBinder_caseTree] at e₁
  have e₂ := Equiv.fixpoint (pureEff := pe) hx hC
  rw [underBinder_caseTree, underBinder_caseTree, ← pl_innerW (g := g) j,
    show (.bv 0 : ITm Empty Φ 3) = pl (.bv 0) (.bv 0 : ITm Empty Φ 1) from rfl] at e₂
  have e₃ := case_caseTree (pe := pe) hL hW n R _ (gRow_hasType j hB) (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j))
  have hH : ∀ k, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.case (gRow j (fun k => flatTm (g.block k)) k) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j)))
      (flatTy R D) := fun k => .case (gRow_hasType j hB k) plL_hasType (pl_hasType (.bv (ι := 0)) hW)
  have e₄ := let_inj_caseTree (pe := pe) n R _ hH j (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j))
    (v := .bv 0) .bv
  have e₅ : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j))
      (.case (gRow j (fun k => flatTm (g.block k)) j) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j)))
      (flatTm (g.block j)) (flatTy R D) := by
    have r := route_block (pe := pe) j (innerX_hasType w j) (w.block j)
    rw [flatTmJ_noTarget j _ _ hj] at r
    exact (row_step (pe := pe) w j j).trans r
  have hbk : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R j)).snoc (R j))
      (pl (.bv 0) (flatTm (g.block j))) (flatTy R D) := pl_hasType .bv (hB j)
  have e₆ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0)) hbk
  have hi₂ : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (flatTm (g.block j))) (.bv 0) = flatTm (g.block j) := by
    simp only [ITm.instantiate, bsubst_pl]
    rw [show (ITm.bsubst (Fin.cases (.bv 0) fun i => .bv i) (.bv 0 : ITm Empty Φ 2) : ITm Empty Φ 1) = .bv 0 from rfl,
      LetIter.LocallyNameless.Regroup.pl_bv_zero]
  rw [hi₂] at e₆
  exact e₁.symm.trans (e₂.trans ((Equiv.let₁ (.refl hx) e₃).trans (e₄.trans
    ((Equiv.let₁ (.refl .bv) (equiv_pl e₅)).trans e₆))))

include w in
/-- **The inner loop is the inlined body.** -/
theorem inner_loop (hj : j ∉ targets (g.block j)) {m : Nat} {δ : BoundCtx (Ty α) m} :
    Equiv pe Γ₀ (δ.snoc S) (.iter (.bv 0) (caseTree (m := m + 1) n (gRow j fun k => flatTm (g.block k))))
      (caseTree (m := m) n fun k => flatTm (Flat.inlineRow j (g.block j) (g.block k))) (flatTy R D) := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0 : ITm Empty Φ 1) (flatTy R D) :=
    .bv
  have hW := innerW_hasType w j
  have hb := caseTree_hasType (β := δ.snoc S) n R _ (gRow_hasType j hB)
  have e₁ : Equiv pe Γ₀ (δ.snoc S) (.iter (.bv 0) (caseTree (m := m + 1) n (gRow j fun k => flatTm (g.block k))))
      (.let₁ (.bv 0) (.case (caseTree (m := m + 1) n (gRow j fun k => flatTm (g.block k))) (pl (.bv 0) (.bv 0))
        (pl (.bv 0) (innerW (g := g) j)))) (flatTy R D) := by
    have h := Equiv.fixpoint (pureEff := pe) (.bv (ι := 0)) hb
    rw [underBinder_caseTree, underBinder_caseTree] at h
    rw [pl_innerW]
    exact h
  have e₂ := case_caseTree (pe := pe) hL hW n R _ (gRow_hasType j hB) (β := δ.snoc S)
  have hH : ∀ k, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (.case (gRow j (fun k => flatTm (g.block k)) k) (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j)))
      (flatTy R D) := fun k => .case (gRow_hasType j hB k) plL_hasType (pl_hasType (.bv (ι := 0)) hW)
  have e₃ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ (m + 1))) (.bv (ι := 0))
    (caseTree_hasType (β := δ.snoc S) n R _ hH)
  rw [show ITm.instantiate (caseTree (m := m + 1) n fun k => ITm.case (gRow j (fun k => flatTm (g.block k)) k)
      (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j))) (.bv 0) =
      caseTree (m := m) n fun k => ITm.case (gRow j (fun k => flatTm (g.block k)) k)
        (pl (.bv 0) (.bv 0)) (pl (.bv 0) (innerW (g := g) j)) from bsubst_caseTree n _ _ rfl] at e₃
  have hXj := innerX_equiv (pe := pe) w j hj
  have e₄ := caseTree_congr (pe := pe) (β := δ) n R _ _ (fun k => by
    have r₁ := row_step (pe := pe) w j k
    have hroute : Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc S)
        (pl (.bv 0) (route j (innerX (g := g) j))) (pl (.bv 0) (route j (flatTm (g.block j)))) (flatTy R D) :=
      equiv_pl (caseTree_congr (pe := pe) (β := BoundCtx.nil) n R _ _ (fun t => by
        by_cases h : t = j
        · simp only [h, ↓reduceIte]
          exact hXj
        · simp only [h, ↓reduceIte]
          exact .refl (.inr (inj_hasType n R t .bv))))
    have r₂ := route_block (pe := pe) j (hB j) (w.block k)
    rw [flatTmJ_inline] at r₂
    exact r₁.trans ((Equiv.case (.refl (hB k)) (.refl (pl_hasType (.bv (ι := 0))
      (.inl .bv : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc PB) (.inl (.bv 0)) (flatTy R D)))) hroute).trans r₂))
  exact e₁.trans ((Equiv.let₁ (.refl .bv) e₂).trans (e₃.trans e₄))

include w in
/-- **Inlining a row into every block is a derivable equivalence**, for a
row that does not jump to itself. -/
theorem inlineRowBlocks_equiv (hj : j ∉ targets (g.block j)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.inlineRowBlocks j) R) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  rw [graphTm_loopK, graphTm_loopK]
  have e₁ := loop_split (pe := pe) j hB (δ := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S) (.bv (ι := 0))
  rw [underBinder_caseTree] at e₁
  have e₂ := inner_loop (pe := pe) w j hj (δ := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S)
  exact .case (.refl (flatTm_hasType' w.entry)) (.refl .bv) (e₁.trans (.iter (.refl .bv) e₂))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inlineRowBlocks_inlineEntry (hj : j ∉ targets (g.block j)) :
    (g.inlineRowBlocks j).inlineEntry j = g.inlineRowAll j := by
  simp only [FiniteCFG.inlineEntry, FiniteCFG.inlineRowBlocks, FiniteCFG.inlineRowAll,
    inlineRow_noTarget j _ _ hj]

include w in
/-- **Inlining a row at every jump, entry included, is a derivable
equivalence**, for a row that does not jump to itself. -/
theorem inlineRowAll_equiv (hj : j ∉ targets (g.block j)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.inlineRowAll j) R) PB := by
  have e := inlineEntry_equiv (pe := pe) (w.inlineRowBlocks j) j
  rw [inlineRowBlocks_inlineEntry j hj] at e
  exact (inlineRowBlocks_equiv w j hj).trans e

omit w in
theorem inlineRowsAll_equiv : ∀ {g : FiniteCFG Φ n exits 0} (_w : Witness g BoundCtx.nil R D) (js : List (Fin n)),
    NoSelfAlong g js → Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.inlineRowsAll js) R) PB
  | _, w', [], _ => .refl w'.graphD.toHasType
  | _, w', j :: js, ⟨hj, hjs⟩ => (inlineRowAll_equiv w' j hj).trans (inlineRowsAll_equiv (w'.inlineRowAll j) js hjs)

end Inner

section Dead

variable {n exits : Nat}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- After inlining a row that does not jump to itself, nothing jumps to it. -/
theorem inlineRow_dead (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : j ∉ targets K) {m : Nat}
    (f : Flat Φ (n + exits) m) : j ∉ targets (Flat.inlineRow j K f) := fun h => by
  rcases targets_inlineRow j K f j h with ⟨_, h₂⟩ | h₁
  · exact h₂ rfl
  · exact hK h₁

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inlineRowAll_dead {g : FiniteCFG Φ n exits 0} (j : Fin n) (hj : j ∉ targets (g.block j)) :
    j ∉ targets (g.inlineRowAll j).entry ∧ ∀ k, j ∉ targets ((g.inlineRowAll j).block k) :=
  ⟨inlineRow_dead j _ hj _, fun _ => inlineRow_dead j _ hj _⟩

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem opFree_inlineRow (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.opFree K = true) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), Flat.opFree f = true → Flat.opFree (Flat.inlineRow j K f) = true
  | _, .br i a, h => by
    by_cases hi : i.val = j.val
    · simp only [Flat.inlineRow, hi, ↓reduceIte, Flat.opFree, Bool.and_eq_true]
      exact ⟨h, flat_opFree_bsubst' (fun _ => rfl) K hK⟩
    · simpa [Flat.inlineRow, hi] using h
  | _, .let₁ a t, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.inlineRow, Flat.opFree, h.1, opFree_inlineRow j K hK t h.2]
  | _, .let₂ a t, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.inlineRow, Flat.opFree, h.1, opFree_inlineRow j K hK t h.2]
  | _, .case e l r, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.inlineRow, Flat.opFree, h.1.1, opFree_inlineRow j K hK l h.1.2, opFree_inlineRow j K hK r h.2]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **One-request blocks survive inlining an operation-free row.** -/
theorem oneRequestBlock_inlineRow (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.opFree K = true) {m : Nat}
    (f : Flat Φ (n + exits) m) (h : oneRequestBlock f = true) : oneRequestBlock (Flat.inlineRow j K f) = true := by
  match f, h with
  | .let₁ (.op g x) k, h =>
    simp only [oneRequestBlock, Bool.and_eq_true] at h
    simp [Flat.inlineRow, oneRequestBlock, h.1, opFree_inlineRow j K hK k h.2]

end Dead

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
