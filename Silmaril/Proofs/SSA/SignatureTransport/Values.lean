module

public import Silmaril.SSA.SignatureTransport.Syntax.Defs

/-!
# Computational variables under signature renaming

Silmaril proofs for Neel Krishnaswami's concurrent model §5.14.
-/

public section

namespace SSA.SignatureTransport.Proofs

variable {S U : Sig} {h : S.Hom U} {Γ Δ : Ctx S} {X Y : S.Ty} {Γ' Δ' : Ctx U}

@[expose] def RenAt (e : h.ctx Γ = Γ') (f : h.ctx Δ = Δ') (ρ : Ren Γ Δ) (σ : Ren Γ' Δ') : Prop :=
  Ren.Over h ρ (e.symm ▸ f.symm ▸ σ)

namespace RenAt

variable {e : h.ctx Γ = Γ'} {f : h.ctx Δ = Δ'} {ρ : Ren Γ Δ} {σ : Ren Γ' Δ'}

theorem lift (k : RenAt e f ρ σ) :
    RenAt (h := h) (Γ := X :: Γ) (Δ := X :: Δ) (congrArg (List.cons _) e)
      (congrArg (List.cons _) f) ρ.lift σ.lift := by
  cases e; cases f; exact Ren.Over.lift k

theorem shift (k : RenAt e f ρ σ) :
    RenAt (Δ := X :: Δ) e (congrArg (List.cons _) f) (ρ.comp Ren.wk) (σ.comp Ren.wk) := by
  cases e; cases f; exact fun _ x => congrArg Var.s (k x)

theorem id (e : h.ctx Γ = Γ') : RenAt e e (Ren.id Γ) (Ren.id Γ') := by
  cases e; exact Ren.Over.id

theorem wk (e : h.ctx Γ = Γ') :
    RenAt (Δ := X :: Γ) e (congrArg (List.cons _) e) Ren.wk Ren.wk := by
  cases e; exact Ren.Over.wk

theorem value (k : RenAt e f ρ σ) (v : Tm S .pure Γ X) :
    (f ▸ (v.ren ρ).map h) = (e ▸ v.map h : Tm U .pure Γ' (h.ty X)).ren σ := by
  cases e; cases f; exact Tm.map_ren h v k

theorem incl (ξ : Comp Γ) : RenAt (marks_ctx h ξ) rfl ξ.incl (marks h ξ).incl := by
  induction ξ with
  | nil => exact fun _ x => nomatch x
  | c ξ ih => exact ih.lift
  | g ξ ih => exact ih.shift

end RenAt

theorem value_lg (ξ : Comp Γ) (v : Tm S .pure ξ.ctx X) :
    v.lg.map h = (value h ξ v).lg :=
  (RenAt.incl (h := h) ξ).value v

end SSA.SignatureTransport.Proofs
