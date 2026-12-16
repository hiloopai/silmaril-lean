module

public import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Zero

/-! Hide an unused argument again, choosing a witness that carries
the missing support. The witness need not be expressible by a pure term. -/

public section
noncomputable section

namespace SSA.BasePreservation.AddressTest.Proofs

open Ref Nom SSA.Std SepAlg BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l b : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ b}
  {r t : RTm (model N) Γ l .reg} {u : RTm (model N) Γ l (.lab b)} {ε : Fx} {μ : Mode}
  {σ : Subst Γ Δ} {D : Assn (model N) Δ}

private def keep (σ : Subst Γ Δ) : Assn (model N) Δ :=
  Assn.emp.and (.pure (fun δ => supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) (by
    intro π δ h a ha
    rw [Model.substEnv_smul, mem_supp_smul]
    exact h (mem_supp_smul.mp ha)))

private theorem inside : Within 0 σ (keep (N := N) σ) :=
  (within_zero_iff (U := keep σ) (fun _ _ h => h.1)).mpr (fun _ h => h.2)

private theorem covers {δ : (model N).env Δ} {a : (model N).ty A}
    (h : extra σ δ ⊆ supp a) : emp ∈ (keep σ.lift).sat (δ, a) := by
  refine ⟨rfl, ?_⟩
  change supp (𝔸 := N) (δ, a) ⊆ supp ((model N).substEnv σ.lift (δ, a))
  rw [Model.substEnv_lift, supp_prod, supp_prod]
  refine Finset.union_subset ?_ Finset.subset_union_right
  intro x hx
  by_cases ho : x ∈ supp (𝔸 := N) ((model N).substEnv σ δ)
  · exact Finset.mem_union_left _ ho
  · exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨hx, ho⟩))

private theorem domain (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    D.Entails (((P.substS σ).wk.star (keep (σ.lift (A := A)))).ex) := by
  intro δ w hw
  obtain ⟨a, ha⟩ := hs δ ⟨w, hw⟩
  exact ⟨a, w, emp, hp δ hw, covers ha, join_emp w⟩

theorem carry_eq (h : Works 0 (wk A (.eqReg L r t P))) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    Proven (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) D) := by
  have q := h σ.lift (keep σ.lift) inside
  simp only [wk, restrict, csubst, subst_wk] at q
  exact .conseqEq (.exEq (.narrowEq q (remove inside.1 _))) (domain hp hs)

theorem carry_reg (h : Works 0 (wk A (.reg μ L r P ε))) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    Proven (.reg μ (L.substS σ) (r.subst σ) D ε) := by
  have q := h σ.lift (keep σ.lift) inside
  simp only [wk, restrict, csubst, subst_wk] at q
  exact .conseq (.exReg (.narrowReg q (remove inside.1 _))) (domain hp hs)

theorem point_eq (h : Works 0 (.eqReg L r t P)) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) D) := by
  refine .conseqEq (.narrowEq (h σ (keep σ) inside) (remove inside.1 _)) ?_
  exact fun δ w hw => ⟨w, emp, hp δ hw, ⟨rfl, hs δ ⟨w, hw⟩⟩, join_emp w⟩

theorem point_reg (h : Works 0 (.reg μ L r P ε)) (hp : D.Entails (P.substS σ))
    (hs : ∀ δ, (D.sat δ).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.reg μ (L.substS σ) (r.subst σ) D ε) := by
  refine .conseq (.narrowReg (h σ (keep σ) inside) (remove inside.1 _)) ?_
  exact fun δ w hw => ⟨w, emp, hp δ hw, ⟨rfl, hs δ ⟨w, hw⟩⟩, join_emp w⟩

variable {Y : LTyR (model N) Δ b} {v : RTm (model N) Γ l (.lab b)}

private theorem entries (hs : ∀ δ x, (Y.at δ x).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    SubD (Y.star (keep σ)) Y := by
  induction Y with
  | top => exact .top
  | prod _ _ ih ik => exact .prod (ih (fun δ x => hs δ (.inl x))) (ik (fun δ x => hs δ (.inr x)))
  | arr A P φ =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨δ, x⟩ w hw
    exact ⟨w, emp, hw, ⟨rfl, hs δ x ⟨w, hw⟩⟩, join_emp w⟩

theorem point_lab (h : Works 0 (.lab μ L u M)) (hp : SubD (M.substS σ) Y)
    (hs : ∀ δ x, (Y.at δ x).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.lab μ (L.substS σ) (u.subst σ) Y) := by
  have q := h σ (keep σ) inside
  exact .subLab (.subLab (.narrowLab q (remove inside.1 _)) (hp.star _)) (entries hs)

theorem point_eqLab (h : Works 0 (.eqLab L u v M)) (hp : SubD (M.substS σ) Y)
    (hs : ∀ δ x, (Y.at δ x).Nonempty → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ)) :
    Proven (.eqLab (L.substS σ) (u.subst σ) (v.subst σ) Y) := by
  have q := h σ (keep σ) inside
  exact .subEq (.subEq (.narrowEqLab q (remove inside.1 _)) (hp.star _)) (entries hs)

private theorem ex_entries (hs : ∀ δ x, (Y.at δ x).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    SubD (Y.wk.star (keep (σ.lift (A := A)))).ex Y := by
  induction Y with
  | top => exact .top
  | prod _ _ ih ik => exact .prod (ih (fun δ x => hs δ (.inl x))) (ik (fun δ x => hs δ (.inr x)))
  | arr B P φ =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨δ, x⟩ w hw
    obtain ⟨a, ha⟩ := hs δ x ⟨w, hw⟩
    exact ⟨a, w, emp, hw, covers ha, join_emp w⟩

theorem carry_lab (h : Works 0 (wk A (.lab μ L u M))) (hp : SubD (M.substS σ) Y)
    (hs : ∀ δ x, (Y.at δ x).Nonempty → ∃ a : (model N).ty A, extra σ δ ⊆ supp a) :
    Proven (.lab μ (L.substS σ) (u.subst σ) Y) := by
  have q := h σ.lift (keep σ.lift) inside
  simp only [wk, restrict, csubst, subst_wk] at q
  exact .subLab (.exLab (.subLab (.narrowLab q (remove inside.1 _)) (hp.wk.star _))) (ex_entries hs)

end SSA.BasePreservation.AddressTest.Proofs
