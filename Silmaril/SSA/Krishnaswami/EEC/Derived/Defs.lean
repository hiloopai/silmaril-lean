module

public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.EEC.SubstLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: derived equations (proofs.md §7.2, and §0.4 for the equational theory)

* §0.4: the equational theory is closed under renaming, `VEq.ren` and `CEq.ren`.  The two
  uniformity rules need the side condition to be stable under renaming, `Side.Stable`; this
  holds for `Side.pure` and `Side.none`.
* 7.2(a): equality is closed under substitution, in both positions.
  - for the stoup: `CEq.ssubst_congr` (and `CEq.ssubst_left`, `CEq.ssubst_right`), by the stoup
    let rule, for every side condition;
  - for one or two variables: `CEq.subst₁_congr`, `VEq.subst₁_congr`, `CEq.subst₂_congr`,
    `VEq.subst₂_congr`, by the β-rules of let and ×, for every side condition;
  - for a simultaneous substitution: `CEq.subst`, `VEq.subst` (equal terms),
    `Cmp.subst_congr`, `Val.subst_congr` (pointwise equal substitutions), and both together
    `CEq.subst_congr`, `VEq.subst_congr`, for a side condition stable under renaming.
* 7.2(b): the seven commuting conversions, `CEq.ssubst_lettens`, `CEq.ssubst_match`,
  `CEq.ssubst_absurd`, `CEq.ssubst_let`, `CEq.ssubst_letpair`, `CEq.ssubst_case`,
  `CEq.ssubst_abort`, for every side condition.

A side condition need not be stable under substitution, and `Side.pure` is not: a pure `h` can
have a free variable, and an impure value can be substituted for it.  So `CEq.subst` is not
proved by induction on the derivation.  It is derived from closure under renaming and the
β-rule of `⇒`, which is the argument of 7.2(a) with `λ` in place of `let`.

Also here: purity is stable under renaming and under substitution of pure terms
(`Cmp.isPure_ren`, `Cmp.isPure_subst`, `Cmp.isPure_ssubst`), and `thunk (force v) = v`
(`VEq.thunk_force`, used in 7.5).
-/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-! ## Equality of terms, and calculation -/

/-- Equal values are provably equal. -/
theorem VEq.of_eq {U : Side S} {Γ : Ctx S} {A : VTy S.Base} {v v' : Val S Γ A} (h : v = v') :
    VEq U v v' := h ▸ .refl v

/-- Equal computations are provably equal. -/
theorem CEq.of_eq {U : Side S} {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P}
    (h : t = t') : CEq U t t' := h ▸ .refl t

instance {U : Side S} {Γ : Ctx S} {A : VTy S.Base} :
    Trans (VEq U (Γ := Γ) (A := A)) (VEq U) (VEq U) := ⟨VEq.trans⟩

instance {U : Side S} {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} :
    Trans (CEq U (Γ := Γ) (Δ := Δ) (P := P)) (CEq U) (CEq U) := ⟨CEq.trans⟩

/-! ## Side conditions stable under renaming -/

/-- A side condition for the uniformity rules is stable when it is closed under renaming.
This is what closure of the equational theory under renaming needs. -/
structure Side.Stable (U : Side S) : Prop where
  ret_ren : ∀ {Γ Γ' : Ctx S} {S₁ S₁' : RTy S.Base} (ρ : Ren Γ Γ')
    (h : Cmp S Γ (some S₁.toC) S₁'.toC), U.ret h → U.ret (h.ren ρ)
  lab_ren : ∀ {Γ Γ' : Ctx S} {M' M : LTy S.Base} (ρ : Ren Γ Γ')
    (h : Cmp S Γ (some M'.toC) M.toC), U.lab h → U.lab (h.ren ρ)

end EEC

end SSA
