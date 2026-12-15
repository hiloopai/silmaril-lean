module

public import Silmaril.SSA.IndexedKrishnaswami.Subst
public import Silmaril.SSA.IndexedKrishnaswami.SubstOps
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Subst

/-! # Expansion commutes with capture-avoiding substitution -/

@[expose] public section

namespace SSA.Indexed

open SSA.EEC (VTy Stoup)

variable {S : Sig} {d : Dialect}

@[simp] theorem Expr.expand_subst {ε : Eff} {Γ : Ctx S} {A : S.Ty} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    (t : Expr d S ε Γ A) → (t.subst σ).expand = t.expand.subst σ :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_subst_expr σ

@[simp] theorem Control.expand_subst {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    (t : Control d S Γ L P) → (t.subst σ).expand = t.expand.subst σ :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_subst_control σ

@[simp] theorem Value.expand_subst {Γ : SSA.EEC.Ctx S} {A : VTy S.Base}
    {Ξ : SSA.EEC.Ctx S} (σ : SSA.EEC.Subst Γ Ξ) :
    (t : Value d S Γ A) → (t.subst σ).expand = t.expand.subst σ :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_subst_value σ

@[simp] theorem Comp.expand_subst {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base}
    {Ξ : SSA.EEC.Ctx S} (σ : SSA.EEC.Subst Γ Ξ) :
    (t : Comp d S Γ Δ P) → (t.subst σ).expand = t.expand.subst σ :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_subst_comp σ

end SSA.Indexed
