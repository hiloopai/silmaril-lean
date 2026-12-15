module

public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.EEC.DualSem.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualSem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-- `⟦Γ⟧` in `M⋆` is `⟦Γᵛ⟧` in `M`. -/
theorem ctx_dual : (Γ : Ctx S) → I.dual.ctx Γ = I.ctx (Ctx.dv Γ) :=
  proof_ctx_dual I

/-! ## Theorem 8.8 -/

/-- A variable has the same denotation in `M⋆` as in `M`. -/
theorem var_dual : {Γ : Ctx S} → {A : VTy S.Base} → (x : Var Γ A) →
    HEqV (I.dual.var x) (I.var x.dv) :=
  @proof_var_dual V _ _ _ S M I

/-- Theorem 8.8 for values, with the equalities of the objects. -/
theorem interpV_dual_heqV : {Γ : Ctx S} → {A : VTy S.Base} → (v : Val S Γ A) →
    HEqV (I.dual.interpV v) (I.interpV v.dv) :=
  @proof_interpV_dual_heqV V _ _ _ S M I
/-- Theorem 8.8 for computations, with the equalities of the objects.  The denotation in `M⋆`
is read as a map of `M`, from `⟦Q⟧` to `Δ̄`. -/
theorem interpC_dual_heqC : {Γ : Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} →
    (t : Cmp S Γ Δ Q) →
    M.HEqC (P := I.dual.ct Q) (Q := I.dual.stp Δ) (I.dual.interpC t) (I.interpC t.dc) :=
  @proof_interpC_dual_heqC V _ _ _ S M I

section Main

variable {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {Q : CTy S.Base}

/-- **Theorem 8.8**, values: `⟦v⟧` in `M⋆` is `⟦vᵛ⟧` in `M`.  The two maps go between the objects
identified by `ctx_dual` and `vt_dual`. -/
theorem interpV_dual (v : Val S Γ A) : HEq (I.dual.interpV v) (I.interpV v.dv) :=
  (I.interpV_dual_heqV v).heq

/-- **Theorem 8.8**, computations: `⟦t⟧` in `M⋆` is `⟦tᶜ⟧` in `M`.  The left side is a map from
`Δ̄` to `⟦Q⟧` in `M⋆`, that is a map from `⟦Q⟧` to `Δ̄` in `M`; the objects are identified by
`ctx_dual`, `ct_dual` and `stp_dual`. -/
theorem interpC_dual (t : Cmp S Γ Δ Q) : HEq (I.dual.interpC t) (I.interpC t.dc) :=
  (I.interpC_dual_heqC t).heq

/-- Theorem 8.8 for values, with the transports written out. -/
theorem interpV_dual_eq (v : Val S Γ A) :
    I.dual.interpV v = eqToHom (I.ctx_dual Γ) ≫ I.interpV v.dv ≫ eqToHom (I.vt_dual A).symm :=
  (I.interpV_dual_heqV v).eq_eqToHom

/-- Theorem 8.8 for computations, with the transports written out. -/
theorem interpC_dual_eq (t : Cmp S Γ Δ Q) :
    I.dual.interpC t =
      eqToHom (I.ctx_dual Γ) ≫ I.interpC t.dc ≫ eqToHom (I.hom_dual Δ Q).symm :=
  (I.interpC_dual_heqC t).toV.eq_eqToHom

/-- Two values have the same denotation in `M⋆` iff their translations have the same denotation
in `M`. -/
theorem interpV_dv_eq_iff (v v' : Val S Γ A) :
    I.interpV v.dv = I.interpV v'.dv ↔ I.dual.interpV v = I.dual.interpV v' :=
  ⟨fun h => eq_of_heq ((I.interpV_dual v).trans ((heq_of_eq h).trans (I.interpV_dual v').symm)),
    fun h => eq_of_heq ((I.interpV_dual v).symm.trans ((heq_of_eq h).trans (I.interpV_dual v')))⟩

/-- Two computations have the same denotation in `M⋆` iff their translations have the same
denotation in `M`. -/
theorem interpC_dc_eq_iff (t t' : Cmp S Γ Δ Q) :
    I.interpC t.dc = I.interpC t'.dc ↔ I.dual.interpC t = I.dual.interpC t' :=
  ⟨fun h => eq_of_heq ((I.interpC_dual t).trans ((heq_of_eq h).trans (I.interpC_dual t').symm)),
    fun h => eq_of_heq ((I.interpC_dual t).symm.trans ((heq_of_eq h).trans (I.interpC_dual t')))⟩

end Main

section Corollary

variable {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {Q : CTy S.Base}

/-- `⟦Γ⟧` in `M` is `⟦Γᵛ⟧` in `M⋆`. -/
theorem ctx_dual' (Γ : Ctx S) : I.ctx Γ = I.dual.ctx (Ctx.dv Γ) := by
  have h := I.dual.ctx_dual Γ
  rwa [I.dual_dual] at h

/-- **Corollary of Theorem 8.8**, values: `⟦v⟧` in `M` is `⟦vᵛ⟧` in `M⋆`. -/
theorem interpV_dual' (v : Val S Γ A) : HEq (I.interpV v) (I.dual.interpV v.dv) := by
  have h := I.dual.interpV_dual v
  rwa [I.dual_dual] at h

/-- **Corollary of Theorem 8.8**, computations: `⟦t⟧` in `M` is `⟦tᶜ⟧` in `M⋆`, because `M⋆⋆` is
`M`. -/
theorem interpC_dual' (t : Cmp S Γ Δ Q) : HEq (I.interpC t) (I.dual.interpC t.dc) := by
  have h := I.dual.interpC_dual t
  rwa [I.dual_dual] at h

/-- Two computations have the same denotation in `M` iff their translations have the same
denotation in `M⋆`. -/
theorem interpC_dc_eq_iff' (t t' : Cmp S Γ Δ Q) :
    I.dual.interpC t.dc = I.dual.interpC t'.dc ↔ I.interpC t = I.interpC t' := by
  have h := I.dual.interpC_dc_eq_iff t t'
  rwa [I.dual_dual] at h

/-- Two values have the same denotation in `M` iff their translations have the same denotation
in `M⋆`. -/
theorem interpV_dv_eq_iff' (v v' : Val S Γ A) :
    I.dual.interpV v.dv = I.dual.interpV v'.dv ↔ I.interpV v = I.interpV v' := by
  have h := I.dual.interpV_dv_eq_iff v v'
  rwa [I.dual_dual] at h

end Corollary

end Interp

end EEC

end SSA
