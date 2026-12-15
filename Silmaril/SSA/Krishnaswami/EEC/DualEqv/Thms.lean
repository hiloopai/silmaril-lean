module

public import Silmaril.SSA.Krishnaswami.EEC.DualEqv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.DualEqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-! ## Purity -/

/-- If `v` is pure then so is `vᵛ`. -/
theorem Val.isPure_dv : ∀ {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A),
    v.isPure = true → v.dv.isPure = true :=
  @Val.proof_isPure_dv S
/-- 7.5: if `t` is pure then so is `tᶜ`. -/
theorem Cmp.isPure_dc : ∀ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    t.isPure = true → t.dc.isPure = true :=
  @Cmp.proof_isPure_dc S

/-- The side condition of the notes is preserved by the translation: the translation of a pure
map is pure. -/
theorem Side.pure_dual : (Side.pure : Side S).Dual Side.pure where
  ret h hh := (Cmp.isPure_cast _ _ _ _).trans (Cmp.isPure_dc h hh)
  lab h hh := (Cmp.isPure_cast _ _ _ _).trans (Cmp.isPure_dc h hh)

/-- The empty side condition is preserved by the translation. -/
theorem Side.none_dual : (Side.none : Side S).Dual Side.none where
  ret _ hh := hh
  lab _ hh := hh

/-! ## 7.5: the translation preserves the equations -/

/-- 7.5 for values: if `v = v'` then `vᵛ = v'ᵛ`. -/
theorem VEq.dv {U U' : Side S} (hU : U.Dual U') : ∀ {Γ : Ctx S} {A : VTy S.Base}
    {v v' : Val S Γ A}, VEq U v v' → VEq U' v.dv v'.dv :=
  @VEq.proof_dv S U U' hU
/-- 7.5 for computations: if `t = t'` then `tᶜ = t'ᶜ`. -/
theorem CEq.dc {U U' : Side S} (hU : U.Dual U') : ∀ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base}
    {t t' : Cmp S Γ Δ P}, CEq U t t' → CEq U' t.dc t'.dc :=
  @CEq.proof_dc S U U' hU

/-! ## The two theories -/

/-- 7.5 for the theory of the notes (`h` pure), for values. -/
theorem VEq.dv_pure {Γ : Ctx S} {A : VTy S.Base} {v v' : Val S Γ A} (h : VEq Side.pure v v') :
    VEq Side.pure v.dv v'.dv := VEq.dv Side.pure_dual h

/-- 7.5 for the theory of the notes (`h` pure), for computations. -/
theorem CEq.dc_pure {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P}
    (h : CEq Side.pure t t') : CEq Side.pure t.dc t'.dc := CEq.dc Side.pure_dual h

/-- 7.5 for the theory without the uniformity rules, for values. -/
theorem VEq.dv_none {Γ : Ctx S} {A : VTy S.Base} {v v' : Val S Γ A} (h : VEq Side.none v v') :
    VEq Side.none v.dv v'.dv := VEq.dv Side.none_dual h

/-- 7.5 for the theory without the uniformity rules, for computations. -/
theorem CEq.dc_none {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P}
    (h : CEq Side.none t t') : CEq Side.none t.dc t'.dc := CEq.dc Side.none_dual h

end EEC

end SSA
