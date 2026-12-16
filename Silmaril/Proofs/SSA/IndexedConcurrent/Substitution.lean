module

public import Silmaril.SSA.IndexedConcurrent.Binding
public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
import Silmaril.Proofs.SSA.IndexedConcurrent.Residual
import Silmaril.Proofs.SSA.IndexedConcurrent.Maps

/-!
# Structural naturality of expansion
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RControl

variable {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

theorem expand_subst (t : RControl d I Γ l p) (σ : Subst Γ Δ) :
    (t.subst σ).expand = t.expand.subst σ := by
  induction t generalizing Δ <;>
    simp only [RControl.subst, RControl.expand, Expr.expand_subst, RTm.subst, tuple_subst, get_subst,
      cases_subst, *]

theorem expand_ren (t : RControl d I Γ l p) (ρ : Ren Γ Δ) :
    (t.ren ρ).expand = t.expand.ren ρ := by
  rw [RControl.ren, expand_subst, r_ofRen]

theorem expand_wk {a : S.Ty} (t : RControl d I Γ l p) :
    (t.wk (a := a)).expand = t.expand.wk :=
  expand_ren t Ren.wk

theorem expand_ssubst (t : RControl d I Γ l p) (θ : RControl d I Γ k (.lab l)) :
    (t.ssubst θ).expand = t.expand.ssubst θ.expand := by
  induction t generalizing k <;>
    simp only [RControl.ssubst, RControl.expand, expand_wk, RTm.ssubst, tuple_ssubst, get_ssubst,
      cases_ssubst, *]

end RControl

namespace CControl

variable {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

theorem expand_subst (t : CControl d T Γ l p) (σ : Subst Γ Δ) :
    (t.subst σ).expand = t.expand.subst σ := by
  induction t generalizing Δ <;>
    simp only [CControl.subst, CControl.expand, Expr.expand_subst, CTm.subst, tuple_subst, get_subst,
      cases_subst, *]

theorem expand_ren (t : CControl d T Γ l p) (ρ : Ren Γ Δ) :
    (t.ren ρ).expand = t.expand.ren ρ := by
  rw [CControl.ren, expand_subst, CTm.subst_ofRen]

theorem expand_wk {a : S.Ty} (t : CControl d T Γ l p) :
    (t.wk (a := a)).expand = t.expand.wk :=
  expand_ren t Ren.wk

theorem expand_ssubst (t : CControl d T Γ l p) (θ : CControl d T Γ k (.lab l)) :
    (t.ssubst θ).expand = t.expand.ssubst θ.expand := by
  induction t generalizing k <;>
    simp only [CControl.ssubst, CControl.expand, expand_wk, CTm.ssubst, tuple_ssubst, get_ssubst,
      cases_ssubst, *]

end CControl

end Silmaril.Proofs.SSA.IndexedConcurrent
