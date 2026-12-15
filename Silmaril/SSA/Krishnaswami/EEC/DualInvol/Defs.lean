module

public import Silmaril.SSA.Krishnaswami.EEC.DualEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualInvol.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: the self-translation is an involution (proofs.md §7.6)

For `Γ ⊢ v : A` the double translation `vᵛᵛ` is a value over `Γᵛᵛ` of type `Aᵛᵛ`, and for
`Γ | Δ ⊢ t : Q` the double translation `tᶜᶜ` is a computation over `Γᵛᵛ` of type `Qᶜᶜ`, whose
stoup is `k : Pᶜᶜ` if `Δ` is `z : P` and `k : I` if `Δ` is empty.  The equations `Γᵛᵛ = Γ`,
`Aᵛᵛ = A`, `Pᶜᶜ = P` (`Ctx.dv_dv`, `VTy.dv_dv`, `CTy.dc_dc`) hold only propositionally, so the
two sides of 7.6 are terms of different (propositionally equal) types.

## Formulation

The theorems are stated with explicit transports, `Val.cast` and `Cmp.cast` of
`SSA/EEC/Dual.lean`:

* `VEq.dv_dv` (7.6(i)): `VEq U (v.dv.dv.cast _ _) v`;
* `CEq.dc_dc_stoup` (7.6(ii)): `CEq U (t.dc.dc.cast _ _ _) t` for `t` with a stoup.  The stoup
  variable of the syntax has no name, so `t[k/z]` is `t`;
* `CEq.dc_dc_empty` (7.6(iii)): `CEq U (t.dc.dc.cast _ _ _) (let ∗ = k; t)` for `t` with an empty
  stoup;
* `CEq.dc_dc_star` (the remark after the statement): `CEq U ((t.dc.dc.cast _ _ _).ssubst ∗) t`.

They hold for every side condition `U`: the proof does not use the uniformity rules.

With 7.5 (`SSA/EEC/DualEqv.lean`) the involution shows that the translation reflects the
equations: `VEq.of_dv`, `CEq.of_dc`, and the equivalences `VEq.dv_iff`, `CEq.dc_iff`
(`CEq.dc_iff_pure` for the theory of the notes).  This consequence is not stated in proofs.md.

The proof does not work with transports.  It uses the relations `VEqH U v v'` and `CEqH U t t'`,
provable equality between terms whose contexts, stoups and types are not assumed equal: by
definition `CEqH U t t'` holds when the indices of `t` and `t'` coincide and `CEq U t t'`.
Each term former is a congruence for these relations (`VEqH.pair`, `CEqH.tens`, …; a former
with an index that no subterm determines takes the equation between the two indices as a
hypothesis).  In such a lemma all the indices are variables, so the equations between them can
be eliminated, which is not possible for `Γᵛᵛ = Γ`.  The induction is then the one of
proofs.md: `Val.dv_dv_veqH : VEqH U v.dv.dv v` and `Cmp.dc_dc_ceqH : CEqH U t.dc.dc t.hat`,
where `t.hat` is the right side of (ii) or (iii) according to the stoup of `t` (the `t̂` of
proofs.md).  `VEqH.iff_cast` and `CEqH.iff_cast` relate the two formulations.

Remark (2) of the proof is `CEq.letstar_stoup_of` and the lemmas `Cmp.hat_tens`, …: a term
former applied to `let ∗ = k; tᵢ` is `let ∗ = k;` of the term former applied to the `tᵢ`.
-/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-! ## Provable equality across equal indices -/

/-- `VEqH U v v'`: the values `v` and `v'` have the same context and type, and `v = v'` is
provable.  The contexts and types are indices, so that the relation can be stated between terms
whose indices are only propositionally equal. -/
inductive VEqH (U : Side S) : {Γ Γ' : Ctx S} → {A A' : VTy S.Base} → Val S Γ A → Val S Γ' A' → Prop
  | mk {Γ : Ctx S} {A : VTy S.Base} {v v' : Val S Γ A} : VEq U v v' → VEqH U v v'

/-- `CEqH U t t'`: the computations `t` and `t'` have the same context, stoup and type, and
`t = t'` is provable. -/
inductive CEqH (U : Side S) : {Γ Γ' : Ctx S} → {Δ Δ' : Stoup S} → {P P' : CTy S.Base} →
    Cmp S Γ Δ P → Cmp S Γ' Δ' P' → Prop
  | mk {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P} : CEq U t t' → CEqH U t t'

section Hetero

variable {U : Side S}

/-- `VEqH` is `VEq` after a transport. -/
theorem VEqH.iff_cast {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A')
    {v : Val S Γ A} {v' : Val S Γ' A'} : VEqH U v v' ↔ VEq U (v.cast hΓ hA) v' := by
  subst hΓ; subst hA
  exact ⟨fun h => by obtain ⟨h⟩ := h; exact h, fun h => ⟨h⟩⟩

/-- `CEqH` is `CEq` after a transport. -/
theorem CEqH.iff_cast {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} (hΓ : Γ = Γ')
    (hΔ : Δ = Δ') (hP : P = P') {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'} :
    CEqH U t t' ↔ CEq U (t.cast hΓ hΔ hP) t' := by
  subst hΓ; subst hΔ; subst hP
  exact ⟨fun h => by obtain ⟨h⟩ := h; exact h, fun h => ⟨h⟩⟩

/-- A provable equation on the left of a `CEqH`. -/
theorem CEqH.of_ceq_left {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {t t₁ : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'} (h : CEq U t t₁) (h' : CEqH U t₁ t') :
    CEqH U t t' := by
  obtain ⟨h'⟩ := h'
  exact ⟨h.trans h'⟩

/-- A provable equation on the right of a `CEqH`. -/
theorem CEqH.trans_right {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {t : Cmp S Γ Δ P} {t₁ t' : Cmp S Γ' Δ' P'} (h : CEqH U t t₁) (h' : CEq U t₁ t') :
    CEqH U t t' := by
  obtain ⟨h⟩ := h
  exact ⟨h.trans h'⟩

/-! ### The term formers are congruences

In each lemma the indices of the two sides are variables.  An index that no subterm determines
comes with an equation. -/

theorem Var.z_heq {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A') :
    HEq (Var.z : Var (A :: Γ) A) (Var.z : Var (A' :: Γ') A') := by
  subst hΓ; subst hA; rfl

theorem Var.s_heq {Γ Γ' : Ctx S} {A A' B B' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A')
    (hB : B = B') {x : Var Γ A} {x' : Var Γ' A'} (h : HEq x x') :
    HEq (Var.s (B := B) x) (Var.s (B := B') x') := by
  subst hΓ; subst hA; subst hB; cases h; rfl

theorem VEqH.var {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A')
    {x : Var Γ A} {x' : Var Γ' A'} (h : HEq x x') : VEqH U (Val.var x) (Val.var x') := by
  subst hΓ; subst hA; cases h
  exact ⟨.refl _⟩

theorem VEqH.unit {Γ Γ' : Ctx S}
    (hΓ : Γ = Γ') :
    VEqH U ((Val.unit : Val S Γ .unit)) ((Val.unit : Val S Γ' .unit)) := by
  subst hΓ
  exact ⟨.refl _⟩

theorem VEqH.pair {Γ Γ' : Ctx S} {A A' : VTy S.Base} {B B' : VTy S.Base}
    {v : Val S Γ A} {v' : Val S Γ' A'} {w : Val S Γ B} {w' : Val S Γ' B'}
    (hv : VEqH U v v') (hw : VEqH U w w') :
    VEqH U (Val.pair v w) (Val.pair v' w') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨hw⟩ := hw
  exact ⟨.pair_congr hv hw⟩

theorem VEqH.inl {Γ Γ' : Ctx S} {A A' : VTy S.Base} {B B' : VTy S.Base}
    {v : Val S Γ A} {v' : Val S Γ' A'}
    (hB : B = B') (hv : VEqH U v v') :
    VEqH U (Val.inl (B := B) v) (Val.inl (B := B') v') := by
  obtain ⟨hv⟩ := hv
  subst hB
  exact ⟨.inl_congr hv⟩

theorem VEqH.inr {Γ Γ' : Ctx S} {A A' : VTy S.Base} {B B' : VTy S.Base}
    {v : Val S Γ B} {v' : Val S Γ' B'}
    (hA : A = A') (hv : VEqH U v v') :
    VEqH U (Val.inr (A := A) v) (Val.inr (A := A') v') := by
  obtain ⟨hv⟩ := hv
  subst hA
  exact ⟨.inr_congr hv⟩

theorem VEqH.llam {Γ Γ' : Ctx S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ (some P) Q} {t' : Cmp S Γ' (some P') Q'}
    (ht : CEqH U t t') :
    VEqH U (Val.llam t) (Val.llam t') := by
  obtain ⟨ht⟩ := ht
  exact ⟨.llam_congr ht⟩

theorem VEqH.let_ {Γ Γ' : Ctx S} {A A' : VTy S.Base} {C C' : VTy S.Base}
    {v : Val S Γ A} {v' : Val S Γ' A'} {w : Val S (A :: Γ) C} {w' : Val S (A' :: Γ') C'}
    (hv : VEqH U v v') (hw : VEqH U w w') :
    VEqH U (Val.let_ v w) (Val.let_ v' w') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨hw⟩ := hw
  exact ⟨.let_congr hv hw⟩

theorem VEqH.letpair {Γ Γ' : Ctx S} {A A' : VTy S.Base} {B B' : VTy S.Base} {C C' : VTy S.Base}
    {v : Val S Γ (.prod A B)} {v' : Val S Γ' (.prod A' B')} {w : Val S (B :: A :: Γ) C}
    {w' : Val S (B' :: A' :: Γ') C'}
    (hv : VEqH U v v') (hw : VEqH U w w') :
    VEqH U (Val.letpair v w) (Val.letpair v' w') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨hw⟩ := hw
  exact ⟨.letpair_congr hv hw⟩

end Hetero

/-! ## The right sides of 7.6(ii) and (iii) -/

/-- The stoup of `tᶜᶜ`, up to `Pᶜᶜ = P`: `z : P` comes back as itself, and the empty stoup
comes back as a stoup of type `I`. -/
@[reducible]
def Stoup.dd : Stoup S → Stoup S
  | none => some .one
  | some P => some P

/-- `t̂`: the right side of 7.6(ii) or 7.6(iii), according to the stoup of `t`.  It is `t` if
`t` has a stoup, and `let ∗ = k; t` if the stoup of `t` is empty. -/
def Cmp.hat {Γ : Ctx S} {Q : CTy S.Base} : {Δ : Stoup S} → Cmp S Γ Δ Q → Cmp S Γ (Stoup.dd Δ) Q
  | none, t => .letstar .stoup t
  | some _, t => t

end EEC

end SSA
