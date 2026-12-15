module

public import Silmaril.SSA.Krishnaswami.Trans.EmbedSubst.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.EmbedSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/EmbedSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open EEC (ofTy ofCtx ofLTy ofCTy)

@[simp]
theorem Ren.emb_var {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (x : Var Γ A) :
    ρ.emb x.emb = (ρ x).emb :=
  Ren.proof_emb_var ρ x

theorem Ren.emb_succ {Δ : Ctx S} {C : S.Ty} : {Γ : Ctx S} → (ρ : Ren Γ Δ) →
    {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    Ren.emb (fun _ z => Var.s (B := C) (ρ z)) y = .s (ρ.emb y) :=
  @Ren.proof_emb_succ S Δ C

@[simp]
theorem Ren.emb_lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    (ρ.lift (A := A)).emb = ρ.emb.lift :=
  Ren.proof_emb_lift ρ

theorem Ren.emb_id : (Γ : Ctx S) → {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    (Ren.id Γ).emb y = y :=
  Ren.proof_emb_id

@[simp]
theorem Ren.emb_wk {Γ : Ctx S} {A : S.Ty} :
    (Ren.wk : Ren Γ (A :: Γ)).emb = EEC.Ren.wk :=
  Ren.proof_emb_wk

theorem Ren.emb_comp {Δ Θ : Ctx S} : {Γ : Ctx S} → (ρ : Ren Γ Δ) → (ρ' : Ren Δ Θ) →
    {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    (ρ.comp ρ').emb y = ρ'.emb (ρ.emb y)
  | [], _, _, _, y => nomatch y
  | _ :: _, ρ, ρ', _, .z => (Ren.emb_var ρ' (ρ .z)).symm
  | _ :: _, ρ, ρ', _, .s y => Ren.emb_comp (fun _ z => ρ (.s z)) ρ' y

namespace Tm

/-- The embedding of pure terms commutes with renaming. -/
theorem toValAux_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (v : Tm S ε Γ A)
    (h : ε = .pure) : (v.ren ρ).toValAux h = (v.toValAux h).ren ρ.emb :=
  proof_toValAux_ren ρ v h

/-- The embedding of pure terms commutes with renaming. -/
theorem toVal_ren {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (v : Tm S .pure Γ A) :
    (v.ren ρ).toVal = v.toVal.ren ρ.emb :=
  proof_toVal_ren ρ v

/-- `E` commutes with renaming. -/
theorem E_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (a : Tm S ε Γ A) :
    (a.ren ρ).E = a.E.ren ρ.emb :=
  proof_E_ren ρ a

end Tm

/-- The embedding of label terms and regions commutes with renaming. -/
theorem LTm.toCmp_ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (ρ : Ren Γ Δ) (u : LTm S Γ L P) :
    (u.ren ρ).toCmp = u.toCmp.ren ρ.emb :=
  LTm.proof_toCmp_ren ρ u

@[simp]
theorem Subst.emb_var {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (x : Var Γ A) :
    σ.emb x.emb = (σ x).toVal :=
  Subst.proof_emb_var σ x

theorem Subst.emb_succ {Δ : Ctx S} {C : S.Ty} : {Γ : Ctx S} → (σ : Subst Γ Δ) →
    {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    Subst.emb (fun _ z => (σ z).wk (B := C)) y = (σ.emb y).wk :=
  @Subst.proof_emb_succ S Δ C

@[simp]
theorem Subst.emb_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    (σ.lift (A := A)).emb = σ.emb.lift :=
  Subst.proof_emb_lift σ

theorem Subst.emb_id_apply : (Γ : Ctx S) → {B : EEC.VTy S.Base} → (y : EEC.Var (ofCtx Γ) B) →
    (Subst.id Γ).emb y = .var y :=
  Subst.proof_emb_id_apply

@[simp]
theorem Subst.emb_id (Γ : Ctx S) : (Subst.id Γ).emb = EEC.Subst.id (ofCtx Γ) :=
  Subst.proof_emb_id Γ

@[simp]
theorem Subst.emb_wk {Γ : Ctx S} {A : S.Ty} :
    (Subst.wk : Subst Γ (A :: Γ)).emb = EEC.Subst.wk :=
  Subst.proof_emb_wk

@[simp]
theorem Subst.emb_cons {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    (σ.cons v).emb = σ.emb.cons v.toVal :=
  Subst.proof_emb_cons σ v

namespace Tm

theorem toValAux_subst {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S ε Γ A)
    (h : ε = .pure) : (v.subst σ).toValAux h = (v.toValAux h).subst σ.emb :=
  proof_toValAux_subst σ v h

/-- The embedding of pure terms commutes with substitution. -/
theorem toVal_subst {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Γ A) :
    (v.subst σ).toVal = v.toVal.subst σ.emb :=
  proof_toVal_subst σ v

end Tm

namespace LTm

/-- The embedding of label terms and regions commutes with substitution of values. -/
theorem toCmp_subst {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (σ : Subst Γ Δ) (u : LTm S Γ L P) :
    (u.subst σ).toCmp = u.toCmp.subst σ.emb :=
  proof_toCmp_subst σ u

/-- The embedding of label terms and regions commutes with substitution for the stoup:
`(u[θ/k])` in λ_lab is `u[θ/k]` in EEC†. -/
theorem toCmp_ssubst {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    ∀ {L₀ : S.LTy} (θ : Lbl S Γ L₀ L), (u.ssubst θ).toCmp = u.toCmp.ssubst θ.toCmp :=
  @proof_toCmp_ssubst S Γ L P u

end LTm

end SSA
