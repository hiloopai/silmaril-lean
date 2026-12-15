module

public import Silmaril.SSA.IndexedKrishnaswami.Lab
public import Silmaril.SSA.IndexedKrishnaswami.EEC
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Retract

/-! # Exact recovery of native binary syntax from ordered quotation -/

@[expose] public section

namespace SSA.Indexed

open Silmaril.SSA.IndexedProducts (Split)
open SSA.EEC (VTy Stoup)

variable {S : Sig}

theorem Expr.expand_quote (d : Dialect) {ε : Eff} {Γ : Ctx S} {A : S.Ty} :
    (t : Tm S ε Γ A) → (Expr.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_expr d

def Expr.split (d : Dialect) {ε : Eff} {Γ : Ctx S} {A : S.Ty} :
    Split (Expr d S ε Γ A) (Tm S ε Γ A) :=
  ⟨expand, quote d, expand_quote d⟩

theorem Control.expand_quote (d : Dialect) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    (t : LTm S Γ L P) → (Control.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_control d

def Control.split (d : Dialect) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    Split (Control d S Γ L P) (LTm S Γ L P) :=
  ⟨expand, quote d, expand_quote d⟩

theorem Value.expand_quote (d : Dialect) {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} :
    (t : SSA.EEC.Val S Γ A) → (Value.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_value d

def Value.split (d : Dialect) {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} :
    Split (Value d S Γ A) (SSA.EEC.Val S Γ A) :=
  ⟨expand, quote d, expand_quote d⟩

theorem Comp.expand_quote (d : Dialect) {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} :
    (t : SSA.EEC.Cmp S Γ Δ P) → (Comp.quote d t).expand = t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.expand_quote_comp d

def Comp.split (d : Dialect) {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} :
    Split (Comp d S Γ Δ P) (SSA.EEC.Cmp S Γ Δ P) :=
  ⟨expand, quote d, expand_quote d⟩

end SSA.Indexed
