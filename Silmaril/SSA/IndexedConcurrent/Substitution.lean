module

public import Silmaril.SSA.IndexedConcurrent.Binding
public import Silmaril.SSA.IndexedConcurrent.Semantics
public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
import Silmaril.Proofs.SSA.IndexedConcurrent.Residual
import Silmaril.Proofs.SSA.IndexedConcurrent.Substitution

/-!
# Literal commutation with substitution and its semantics

Value substitutions use the native pure grammar. An indexed replacement
family supplies such a substitution by pointwise expansion.
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RControl

variable {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

@[simp] theorem expand_subst (t : RControl d I Γ l p) (σ : Subst Γ Δ) :
    (t.subst σ).expand = t.expand.subst σ :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.expand_subst t σ

@[simp] theorem expand_ren (t : RControl d I Γ l p) (ρ : Ren Γ Δ) :
    (t.ren ρ).expand = t.expand.ren ρ :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.expand_ren t ρ

@[simp] theorem expand_wk {a : S.Ty} (t : RControl d I Γ l p) :
    (t.wk (a := a)).expand = t.expand.wk :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.expand_wk t

@[simp] theorem expand_ssubst (t : RControl d I Γ l p) (θ : RControl d I Γ k (.lab l)) :
    (t.ssubst θ).expand = t.expand.ssubst θ.expand :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.expand_ssubst t θ

theorem den_subst (t : RControl d I Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (t.subst σ).den δ = t.den (I.substEnv σ δ) := by
  rw [den, expand_subst, RTm.den_subst, den]

theorem den_ren (t : RControl d I Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (t.ren ρ).den δ = t.den (I.renEnv ρ δ) := by
  rw [den, expand_ren, RTm.den_ren, den]

theorem den_ssubst (t : RControl d I Γ l p) (θ : RControl d I Γ k (.lab l)) (γ : I.env Γ) :
    (t.ssubst θ).den γ = (slet θ t).den γ := by
  rw [den, expand_ssubst, RTm.den_ssubst]
  rfl

theorem subst_comp {Ξ : Ctx S} (t : RControl d I Γ l p) (σ : Subst Γ Δ) (τ : Subst Δ Ξ) :
    ((t.subst σ).subst τ).expand = (t.subst (σ.comp τ)).expand := by
  simp only [expand_subst, Silmaril.Proofs.SSA.IndexedConcurrent.r_comp]

theorem ssubst_subst (t : RControl d I Γ l p) (θ : RControl d I Γ k (.lab l)) (σ : Subst Γ Δ) :
    ((t.ssubst θ).subst σ).expand = ((t.subst σ).ssubst (θ.subst σ)).expand := by
  simp only [expand_subst, expand_ssubst, Silmaril.Proofs.SSA.IndexedConcurrent.r_stoup]

end RControl

namespace CControl

variable {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

@[simp] theorem expand_subst (t : CControl d T Γ l p) (σ : Subst Γ Δ) :
    (t.subst σ).expand = t.expand.subst σ :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.expand_subst t σ

@[simp] theorem expand_ren (t : CControl d T Γ l p) (ρ : Ren Γ Δ) :
    (t.ren ρ).expand = t.expand.ren ρ :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.expand_ren t ρ

@[simp] theorem expand_wk {a : S.Ty} (t : CControl d T Γ l p) :
    (t.wk (a := a)).expand = t.expand.wk :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.expand_wk t

@[simp] theorem expand_ssubst (t : CControl d T Γ l p) (θ : CControl d T Γ k (.lab l)) :
    (t.ssubst θ).expand = t.expand.ssubst θ.expand :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.expand_ssubst t θ

theorem den_subst (t : CControl d T Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (t.subst σ).den δ = t.den (I.substEnv σ δ) := by
  rw [den, expand_subst, CTm.den_subst, den]

theorem den_ren (t : CControl d T Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (t.ren ρ).den δ = t.den (I.renEnv ρ δ) := by
  rw [den, expand_ren, CTm.den_ren, den]

theorem den_ssubst (t : CControl d T Γ l p) (θ : CControl d T Γ k (.lab l)) (γ : I.env Γ) :
    (t.ssubst θ).den γ = (slet θ t).den γ := by
  rw [den, expand_ssubst, CTm.den_ssubst]
  rfl

theorem subst_comp {Ξ : Ctx S} (t : CControl d T Γ l p) (σ : Subst Γ Δ) (τ : Subst Δ Ξ) :
    ((t.subst σ).subst τ).expand = (t.subst (σ.comp τ)).expand := by
  simp only [expand_subst, CTm.subst_subst]

theorem ssubst_subst (t : CControl d T Γ l p) (θ : CControl d T Γ k (.lab l)) (σ : Subst Γ Δ) :
    ((t.ssubst θ).subst σ).expand = ((t.subst σ).ssubst (θ.subst σ)).expand := by
  simp only [expand_subst, expand_ssubst, CTm.ssubst_subst]

end CControl

end SSA.Indexed
