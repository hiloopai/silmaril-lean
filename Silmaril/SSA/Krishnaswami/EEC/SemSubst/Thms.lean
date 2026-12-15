module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
import Silmaril.Proofs.SSA.Krishnaswami.EEC.SemSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/SemSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: substitution in a model (proofs.md §8.5)

* `interpV_ren`, `interpC_ren`, `interpV_subst`, `interpC_subst`: renaming and substitution of
  values are reindexing.
* `interpC_ssubst`: substitution for the stoup is composition, `⟦u[t/z]⟧ = ⟦t⟧ ; ⟦u⟧`.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc


namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-! ## Renamings -/

@[reassoc (attr := simp)]
theorem ren_var {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (x : Var Γ A) :
    I.ren ρ ≫ I.var x = I.var (ρ x) :=
  proof_ren_var I ρ x

theorem ren_succ {Γ Γ' : Ctx S} {B : VTy S.Base} (ρ : Ren Γ Γ') :
    I.ren (fun _ x => Var.s (B := B) (ρ x)) = fst _ _ ≫ I.ren ρ :=
  proof_ren_succ I ρ

@[simp]
theorem ren_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    I.ren (ρ.lift (A := A)) = I.ren ρ ▷ I.vt A :=
  proof_ren_lift I ρ

@[simp]
theorem ren_id (Γ : Ctx S) : I.ren (Ren.id Γ) = 𝟙 _ :=
  proof_ren_id I Γ

@[simp]
theorem ren_wk {Γ : Ctx S} {A : VTy S.Base} : I.ren (Ren.wk : Ren Γ (A :: Γ)) = fst _ _ :=
  proof_ren_wk I

@[simp]
theorem ren_wk_wk {Γ : Ctx S} {A B : VTy S.Base} :
    I.ren (Ren.wk.comp Ren.wk : Ren Γ (A :: B :: Γ)) = fst _ _ ≫ fst _ _ :=
  proof_ren_wk_wk I

/-- Renaming a value precomposes its denotation. -/
theorem interpV_ren : {Γ Γ' : Ctx S} → {A : VTy S.Base} → (ρ : Ren Γ Γ') → (v : Val S Γ A) →
    I.interpV (v.ren ρ) = I.ren ρ ≫ I.interpV v :=
  @proof_interpV_ren V _ _ _ S M I
/-- Renaming a computation reindexes its denotation. -/
theorem interpC_ren : {Γ Γ' : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → (ρ : Ren Γ Γ') →
    (t : Cmp S Γ Δ P) → I.interpC (t.ren ρ) = I.ren ρ ≫ I.interpC t :=
  @proof_interpC_ren V _ _ _ S M I

/-! ## Substitutions -/

@[reassoc (attr := simp)]
theorem subst_var {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (x : Var Γ A) :
    I.subst σ ≫ I.var x = I.interpV (σ x) :=
  proof_subst_var I σ x

theorem subst_succ {Γ Γ' : Ctx S} {B : VTy S.Base} (σ : Subst Γ Γ') :
    I.subst (fun _ x => (σ x).wk (B := B)) = fst _ _ ≫ I.subst σ :=
  proof_subst_succ I σ

@[simp]
theorem subst_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') :
    I.subst (σ.lift (A := A)) = I.subst σ ▷ I.vt A :=
  proof_subst_lift I σ

@[simp]
theorem subst_id (Γ : Ctx S) : I.subst (Subst.id Γ) = 𝟙 _ :=
  proof_subst_id I Γ

@[simp]
theorem subst_wk {Γ : Ctx S} {A : VTy S.Base} :
    I.subst (Subst.wk : Subst Γ (A :: Γ)) = fst _ _ :=
  proof_subst_wk I

@[simp]
theorem subst_cons {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ' A) :
    I.subst (σ.cons v) = lift (I.subst σ) (I.interpV v) :=
  proof_subst_cons I σ v

@[simp]
theorem subst_pair {Γ : Ctx S} {A B : VTy S.Base} :
    I.subst (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)) =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) :=
  proof_subst_pair I

/-- Substituting in a value precomposes its denotation. -/
theorem interpV_subst : {Γ Γ' : Ctx S} → {A : VTy S.Base} → (σ : Subst Γ Γ') → (v : Val S Γ A) →
    I.interpV (v.subst σ) = I.subst σ ≫ I.interpV v :=
  @proof_interpV_subst V _ _ _ S M I
/-- Substituting in a computation reindexes its denotation. -/
theorem interpC_subst : {Γ Γ' : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → (σ : Subst Γ Γ') →
    (t : Cmp S Γ Δ P) → I.interpC (t.subst σ) = I.subst σ ≫ I.interpC t :=
  @proof_interpC_subst V _ _ _ S M I

/-! ## Substitution for the stoup -/

/-- Substitution for the stoup is composition: `⟦u[t/z]⟧ = ⟦t⟧ ; ⟦u⟧` (proofs.md §8.5). -/
theorem interpC_ssubst : {Γ : Ctx S} → {Δ : Stoup S} → {P Q : CTy S.Base} →
    (u : Cmp S Γ (some P) Q) → (t : Cmp S Γ Δ P) →
    I.interpC (u.ssubst t) = M.comp (I.interpC t) (I.interpC u) :=
  @proof_interpC_ssubst V _ _ _ S M I

end Interp

end EEC

end SSA
