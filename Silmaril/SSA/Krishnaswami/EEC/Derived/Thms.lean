module

public import Silmaril.SSA.Krishnaswami.EEC.Derived.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.Derived

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-! ## Purity -/

/-- Renaming preserves purity of values. -/
theorem Val.isPure_ren : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (v : Val S Γ A),
    (v.ren ρ).isPure = v.isPure :=
  @Val.proof_isPure_ren S
/-- Renaming preserves purity of computations. -/
theorem Cmp.isPure_ren : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (ρ : Ren Γ Γ')
    (t : Cmp S Γ Δ P), (t.ren ρ).isPure = t.isPure :=
  @Cmp.proof_isPure_ren S

/-- Lifting a substitution of pure values gives a substitution of pure values. -/
theorem Subst.isPure_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {σ : Subst Γ Γ'}
    (h : ∀ (B : VTy S.Base) (x : Var Γ B), (σ x).isPure = true) :
    ∀ (B : VTy S.Base) (x : Var (A :: Γ) B), (σ.lift x).isPure = true :=
  Subst.proof_isPure_lift h

/-- Substituting pure values preserves purity of values. -/
theorem Val.isPure_subst : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} {σ : Subst Γ Γ'}
    (_ : ∀ (B : VTy S.Base) (x : Var Γ B), (σ x).isPure = true) (v : Val S Γ A),
    (v.subst σ).isPure = v.isPure :=
  @Val.proof_isPure_subst S
/-- Substituting pure values preserves purity of computations. -/
theorem Cmp.isPure_subst : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {σ : Subst Γ Γ'}
    (_ : ∀ (B : VTy S.Base) (x : Var Γ B), (σ x).isPure = true) (t : Cmp S Γ Δ P),
    (t.subst σ).isPure = t.isPure :=
  @Cmp.proof_isPure_subst S

/-- Substituting a pure computation for the stoup of a pure computation gives a pure
computation. -/
theorem Cmp.isPure_ssubst : ∀ {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base}
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P), u.isPure = true → t.isPure = true →
    (u.ssubst t).isPure = true :=
  @Cmp.proof_isPure_ssubst S

/-- The side condition of the notes, purity, is stable. -/
theorem Side.pure_stable : (Side.pure : Side S).Stable where
  ret_ren ρ h hh := (Cmp.isPure_ren ρ h).trans hh
  lab_ren ρ h hh := (Cmp.isPure_ren ρ h).trans hh

/-- The empty side condition is stable. -/
theorem Side.none_stable : (Side.none : Side S).Stable where
  ret_ren _ _ hh := hh
  lab_ren _ _ hh := hh

/-! ## Closure under renaming (proofs.md §0.4) -/

/-- Equality of values is closed under renaming. -/
theorem VEq.ren {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    {v v' : Val S Γ A}, VEq U v v' → VEq U (v.ren ρ) (v'.ren ρ) :=
  @VEq.proof_ren S U hU
/-- Equality of computations is closed under renaming. -/
theorem CEq.ren {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base}
    (ρ : Ren Γ Γ') {t t' : Cmp S Γ Δ P}, CEq U t t' → CEq U (t.ren ρ) (t'.ren ρ) :=
  @CEq.proof_ren S U hU

/-- Equality of values is closed under weakening. -/
theorem VEq.wk {U : Side S} (hU : U.Stable) {Γ : Ctx S} {A B : VTy S.Base} {v v' : Val S Γ A}
    (h : VEq U v v') : VEq U (v.wk (B := B)) v'.wk := h.ren hU _

/-- Equality of computations is closed under weakening. -/
theorem CEq.wk {U : Side S} (hU : U.Stable) {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base}
    {B : VTy S.Base} {t t' : Cmp S Γ Δ P} (h : CEq U t t') : CEq U (t.wk (B := B)) t'.wk :=
  h.ren hU _

/-! ## 7.2(a): closure under substitution for the stoup -/

section Stoup

variable {U : Side S} {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base}

/-- 7.2(a): if `e = e'` then `e[s/z] = e'[s/z]`. -/
theorem CEq.ssubst_left {e e' : Cmp S Γ (some P) Q} (h : CEq U e e') (s : Cmp S Γ Δ P) :
    CEq U (e.ssubst s) (e'.ssubst s) :=
  (CEq.slet_beta s e).symm.trans ((CEq.slet_congr (.refl s) h).trans (.slet_beta s e'))

/-- 7.2(a): if `s = s'` then `e[s/z] = e[s'/z]`. -/
theorem CEq.ssubst_right (e : Cmp S Γ (some P) Q) {s s' : Cmp S Γ Δ P} (h : CEq U s s') :
    CEq U (e.ssubst s) (e.ssubst s') :=
  CEq.proof_ssubst_right e h

/-- 7.2(a) for the stoup, in both positions. -/
theorem CEq.ssubst_congr {e e' : Cmp S Γ (some P) Q} {s s' : Cmp S Γ Δ P} (he : CEq U e e')
    (hs : CEq U s s') : CEq U (e.ssubst s) (e'.ssubst s') :=
  (CEq.slet_beta s e).symm.trans ((CEq.slet_congr hs he).trans (.slet_beta s' e'))

end Stoup

/-! ## 7.2(a): closure under substitution for one or two variables

These follow from the β-rules of `let` and `×`, as in the proof of 7.2(a), and hold for every
side condition. -/

section Single

variable {U : Side S} {Γ : Ctx S}

/-- 7.2(a): if `e = e'` and `v = v'` then `e[v/x] = e'[v'/x]`, for computations. -/
theorem CEq.subst₁_congr {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
    {e e' : Cmp S (A :: Γ) Δ P} {v v' : Val S Γ A} (he : CEq U e e') (hv : VEq U v v') :
    CEq U (e.subst₁ v) (e'.subst₁ v') :=
  (CEq.let_beta v e).symm.trans ((CEq.let_congr hv he).trans (.let_beta v' e'))

/-- 7.2(a): if `e = e'` and `v = v'` then `e[v/x] = e'[v'/x]`, for values. -/
theorem VEq.subst₁_congr {A C : VTy S.Base} {e e' : Val S (A :: Γ) C} {v v' : Val S Γ A}
    (he : VEq U e e') (hv : VEq U v v') : VEq U (e.subst₁ v) (e'.subst₁ v') :=
  (VEq.let_beta v e).symm.trans ((VEq.let_congr hv he).trans (.let_beta v' e'))

/-- 7.2(a) for two variables, for computations. -/
theorem CEq.subst₂_congr {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
    {e e' : Cmp S (B :: A :: Γ) Δ P} {v v' : Val S Γ A} {w w' : Val S Γ B} (he : CEq U e e')
    (hv : VEq U v v') (hw : VEq U w w') : CEq U (e.subst₂ v w) (e'.subst₂ v' w') :=
  (CEq.pair_beta v w e).symm.trans
    ((CEq.letpair_congr (.pair_congr hv hw) he).trans (.pair_beta v' w' e'))

/-- 7.2(a) for two variables, for values. -/
theorem VEq.subst₂_congr {A B C : VTy S.Base} {e e' : Val S (B :: A :: Γ) C} {v v' : Val S Γ A}
    {w w' : Val S Γ B} (he : VEq U e e') (hv : VEq U v v') (hw : VEq U w w') :
    VEq U (e.subst₂ v w) (e'.subst₂ v' w') :=
  (VEq.pair_beta v w e).symm.trans
    ((VEq.letpair_congr (.pair_congr hv hw) he).trans (.pair_beta v' w' e'))

end Single

/-! ## 7.2(a): closure under simultaneous substitution -/

/-- Equality of computations is closed under simultaneous substitution of values.

The proof is by induction on the context: a substitution out of `A :: Γ` is a substitution out
of `Γ` under `λ`, followed by `⇒`-β.  At the empty context it is a renaming. -/
theorem CEq.subst {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S}
    {P : CTy S.Base} (σ : Subst Γ Γ') {e e' : Cmp S Γ Δ P}, CEq U e e' →
    CEq U (e.subst σ) (e'.subst σ) :=
  @CEq.proof_subst S U hU

/-- Equality of values is closed under simultaneous substitution of values.

By induction on the derivation; the computations under `λ°` are covered by `CEq.subst`. -/
theorem VEq.subst {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base}
    (σ : Subst Γ Γ') {v v' : Val S Γ A}, VEq U v v' → VEq U (v.subst σ) (v'.subst σ) :=
  @VEq.proof_subst S U hU

/-- Lifting pointwise equal substitutions. -/
theorem Subst.lift_veq {U : Side S} (hU : U.Stable) {Γ Γ' : Ctx S} {A : VTy S.Base}
    {σ τ : Subst Γ Γ'} (h : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x)) :
    ∀ (B : VTy S.Base) (x : Var (A :: Γ) B), VEq U (σ.lift x) (τ.lift x) :=
  Subst.proof_lift_veq hU h

/-- 7.2(a): pointwise equal substitutions give equal values. -/
theorem Val.subst_congr {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base}
    {σ τ : Subst Γ Γ'} (_ : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x))
    (v : Val S Γ A), VEq U (v.subst σ) (v.subst τ) :=
  @Val.proof_subst_congr S U hU
/-- 7.2(a): pointwise equal substitutions give equal computations. -/
theorem Cmp.subst_congr {U : Side S} (hU : U.Stable) : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S}
    {P : CTy S.Base} {σ τ : Subst Γ Γ'}
    (_ : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x)) (t : Cmp S Γ Δ P),
    CEq U (t.subst σ) (t.subst τ) :=
  @Cmp.proof_subst_congr S U hU

/-- 7.2(a) for simultaneous substitution of values, in both positions, for values. -/
theorem VEq.subst_congr {U : Side S} (hU : U.Stable) {Γ Γ' : Ctx S} {A : VTy S.Base}
    {σ τ : Subst Γ Γ'} (h : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x))
    {v v' : Val S Γ A} (hv : VEq U v v') : VEq U (v.subst σ) (v'.subst τ) :=
  (hv.subst hU σ).trans (Val.subst_congr hU h v')

/-- 7.2(a) for simultaneous substitution of values, in both positions, for computations. -/
theorem CEq.subst_congr {U : Side S} (hU : U.Stable) {Γ Γ' : Ctx S} {Δ : Stoup S}
    {P : CTy S.Base} {σ τ : Subst Γ Γ'}
    (h : ∀ (B : VTy S.Base) (x : Var Γ B), VEq U (σ x) (τ x)) {t t' : Cmp S Γ Δ P}
    (ht : CEq U t t') : CEq U (t.subst σ) (t'.subst τ) :=
  (ht.subst hU σ).trans (Cmp.subst_congr hU h t')

/-! ## 7.2(b): commuting conversions

`e` is a computation with a stoup variable.  The variables bound by an elimination are not
free in `e`, so under the binder `e` appears weakened. -/

section Commuting

variable {U : Side S} {Γ : Ctx S} {Δ : Stoup S}

/-- 7.2(b), line 1: `e[(let F x ⊗ z = s; u)/w] = let F x ⊗ z = s; e[u/w]`. -/
theorem CEq.ssubst_lettens {A : VTy S.Base} {P Q R : CTy S.Base} (e : Cmp S Γ (some Q) R)
    (s : Cmp S Γ Δ (.tensor A P)) (u : Cmp S (A :: Γ) (some P) Q) :
    CEq U (e.ssubst (.lettens s u)) (.lettens s (e.wk.ssubst u)) :=
  CEq.proof_ssubst_lettens e s u

/-- 7.2(b), line 2:
`e[match s {inl z₁. u₁; inr z₂. u₂}/w] = match s {inl z₁. e[u₁/w]; inr z₂. e[u₂/w]}`. -/
theorem CEq.ssubst_match {P Q Q' R : CTy S.Base} (e : Cmp S Γ (some Q') R)
    (s : Cmp S Γ Δ (.oplus P Q)) (u₁ : Cmp S Γ (some P) Q') (u₂ : Cmp S Γ (some Q) Q') :
    CEq U (e.ssubst (.match_ s u₁ u₂)) (.match_ s (e.ssubst u₁) (e.ssubst u₂)) :=
  CEq.proof_ssubst_match e s u₁ u₂

/-- 7.2(b), line 3: `e[absurd s/w] = absurd s`. -/
theorem CEq.ssubst_absurd {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R) (s : Cmp S Γ Δ .empty) :
    CEq U (e.ssubst (.absurd s)) (.absurd s) := by
  have h := CEq.empty_eta (U := U) s (e.ssubst (.absurd .stoup))
  simp only [Cmp.ssubst_ssubst, Cmp.ssubst] at h
  exact h.symm

/-- 7.2(b), line 4: `e[(let x = v; u)/w] = let x = v; e[u/w]`. -/
theorem CEq.ssubst_let {A : VTy S.Base} {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R)
    (v : Val S Γ A) (u : Cmp S (A :: Γ) Δ Q) :
    CEq U (e.ssubst (.let_ v u)) (.let_ v (e.wk.ssubst u)) :=
  (CEq.ssubst_right e (.let_beta v u)).trans
    ((CEq.let_beta v (e.wk.ssubst u)).trans (.of_eq (Cmp.wk_ssubst_subst₁ e u v))).symm

/-- 7.2(b), line 5: `e[(let (x, y) = v; u)/w] = let (x, y) = v; e[u/w]`. -/
theorem CEq.ssubst_letpair {A B : VTy S.Base} {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R)
    (v : Val S Γ (.prod A B)) (u : Cmp S (B :: A :: Γ) Δ Q) :
    CEq U (e.ssubst (.letpair v u)) (.letpair v ((e.ren (Ren.wk.comp Ren.wk)).ssubst u)) :=
  CEq.proof_ssubst_letpair e v u

/-- 7.2(b), line 6:
`e[case v {ιl x. u₁; ιr y. u₂}/w] = case v {ιl x. e[u₁/w]; ιr y. e[u₂/w]}`. -/
theorem CEq.ssubst_case {A B : VTy S.Base} {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R)
    (v : Val S Γ (.sum A B)) (u₁ : Cmp S (A :: Γ) Δ Q) (u₂ : Cmp S (B :: Γ) Δ Q) :
    CEq U (e.ssubst (.case v u₁ u₂)) (.case v (e.wk.ssubst u₁) (e.wk.ssubst u₂)) :=
  CEq.proof_ssubst_case e v u₁ u₂

/-- 7.2(b), line 7: `e[abort v/w] = abort v`. -/
theorem CEq.ssubst_abort {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R) (v : Val S Γ .zero) :
    CEq U (e.ssubst (.abort (Δ := Δ) v)) (.abort v) := by
  have h := CEq.zero_eta (U := U) v (e.wk.ssubst (.abort (Δ := Δ) (.var .z)))
  rw [Cmp.wk_ssubst_subst₁] at h
  exact h.symm

/-! Two more conversions of the same kind, for the eliminations that bind no value variable.
They are not among the seven of 7.2(b); 7.4(b) and 7.6 use them. -/

/-- `e[(let z = s; u)/w] = let z = s; e[u/w]`, by the stoup let rule. -/
theorem CEq.ssubst_slet {P Q R : CTy S.Base} (e : Cmp S Γ (some Q) R) (s : Cmp S Γ Δ P)
    (u : Cmp S Γ (some P) Q) : CEq U (e.ssubst (.slet s u)) (.slet s (e.ssubst u)) :=
  (CEq.ssubst_right e (.slet_beta s u)).trans
    ((CEq.slet_beta s (e.ssubst u)).trans (.of_eq (Cmp.ssubst_ssubst e u s))).symm

/-- `e[(let ∗ = s; u)/w] = let ∗ = s; e[u/w]`, by I-η and I-β. -/
theorem CEq.ssubst_letstar {Q R : CTy S.Base} (e : Cmp S Γ (some Q) R) (s : Cmp S Γ Δ .one)
    (u : Cmp S Γ none Q) : CEq U (e.ssubst (.letstar s u)) (.letstar s (e.ssubst u)) := by
  have h := CEq.one_eta (U := U) s (e.ssubst (.letstar .stoup u))
  simp only [Cmp.ssubst_ssubst, Cmp.ssubst] at h
  exact h.symm.trans (.letstar_congr (.refl s) (CEq.ssubst_right e (.one_beta u)))

end Commuting

/-! ## The derived rules for `U P := I ⊸ P` -/

/-- `thunk (force v) = v`, by I-η and ⊸-η (proofs 7.5).  The other rule is
`CEq.force_thunk`. -/
theorem VEq.thunk_force (U : Side S) {Γ : Ctx S} {P : CTy S.Base} (v : Val S Γ (.U P)) :
    VEq U (.thunk (.force v)) v := by
  have h := CEq.one_eta (U := U) (.stoup (Γ := Γ)) (.lapp v .stoup)
  simp only [Cmp.ssubst] at h
  exact (VEq.llam_congr h).trans (.lolli_eta v)

end EEC

end SSA
