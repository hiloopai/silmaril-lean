module

public import Silmaril.SSA.Krishnaswami.Complete.Inst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Inst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open Tm

theorem Subst.proof_eq_one {Γ : Ctx S} {A : S.Ty} (σ : Subst [A] Γ) : σ = Subst.one (σ .z) := by
  funext B x
  cases x with
  | z => rfl
  | s x => nomatch x

namespace Tm

@[local tmnorm]
theorem proof_subst_eq_inst {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (σ : Subst [A] Γ) :
    a.subst σ = a.inst (σ .z) := by
  rw [inst, ← Subst.proof_eq_one]

@[local tmnorm]
theorem proof_ren_eq_inst {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (ρ : Ren [A] Γ) :
    a.ren ρ = a.inst (.var (ρ .z)) := by
  rw [← subst_ofRen, proof_subst_eq_inst]; rfl

@[local tmnorm]
theorem proof_inst_subst {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (v : Tm S .pure Γ A)
    (σ : Subst Γ Δ) : (a.inst v).subst σ = a.inst (v.subst σ) := by
  rw [inst, subst_subst, proof_subst_eq_inst]; rfl

@[local tmnorm]
theorem proof_inst_ren {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (v : Tm S .pure Γ A)
    (ρ : Ren Γ Δ) : (a.inst v).ren ρ = a.inst (v.ren ρ) := by
  rw [inst, ren_subst, proof_subst_eq_inst]; rfl

@[local tmnorm]
theorem proof_inst_inst {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (a : Tm S ε [B] C) (v : Tm S .pure [A] B)
    (w : Tm S .pure Γ A) : (a.inst v).inst w = a.inst (v.inst w) :=
  proof_inst_subst a v _

@[local tmnorm]
theorem proof_inst_var {ε : Eff} {A B : S.Ty} (a : Tm S ε [A] B) : a.inst (.var .z) = a := by
  have h := proof_subst_eq_inst a (Subst.id [A])
  rw [subst_id] at h
  exact h.symm

theorem proof_up_inst {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure [A] B) (w : Tm S .pure Γ A) :
    (v.inst w).up (ε := ε) = v.up.inst w :=
  up_subst v _

@[local tmnorm]
theorem proof_inst_up {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure [A] B) (w : Tm S .pure Γ A) :
    (v.up : Tm S ε [A] B).inst w = (v.inst w).up :=
  (proof_up_inst v w).symm

@[local tmnorm]
theorem proof_subst_up {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (v.up : Tm S ε Γ A).subst σ = (v.subst σ).up :=
  (up_subst v σ).symm

@[local tmnorm]
theorem proof_ren_up {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (v.up : Tm S ε Γ A).ren ρ = (v.ren ρ).up :=
  (up_ren v ρ).symm

section Formers

variable {ε : Eff} {Γ : Ctx S} {X : S.Ty} (v : Tm S .pure Γ X)

@[local tmnorm] theorem proof_var_inst : (Tm.var .z : Tm S ε [X] X).inst v = v.up := rfl

@[local tmnorm] theorem proof_pop_inst (p : S.POp) (a : Tm S ε [X] (S.psrc p)) :
    (Tm.pop p a).inst v = .pop p (a.inst v) := rfl

@[local tmnorm] theorem proof_eop_inst (f : S.EOp) (a : Tm S .imp [X] (S.esrc f)) :
    (Tm.eop f a).inst v = .eop f (a.inst v) := rfl

@[local tmnorm] theorem proof_let_inst {A B : S.Ty} (a : Tm S ε [X] A) (b : Tm S ε [A, X] B) :
    (Tm.let_ a b).inst v = .let_ (a.inst v) (b.subst (Subst.one v).lift) := rfl

@[local tmnorm] theorem proof_unit_inst : (Tm.unit : Tm S ε [X] .unit).inst v = .unit := rfl

@[local tmnorm] theorem proof_pair_inst {A B : S.Ty} (a : Tm S ε [X] A) (b : Tm S ε [X] B) :
    (Tm.pair a b).inst v = .pair (a.inst v) (b.inst v) := rfl

@[local tmnorm] theorem proof_letpair_inst {A B C : S.Ty} (a : Tm S ε [X] (.prod A B))
    (c : Tm S ε [B, A, X] C) :
    (Tm.letpair a c).inst v = .letpair (a.inst v) (c.subst (Subst.one v).lift.lift) := rfl

@[local tmnorm] theorem proof_inl_inst {A B : S.Ty} (a : Tm S ε [X] A) :
    (Tm.inl (B := B) a).inst v = .inl (a.inst v) := rfl

@[local tmnorm] theorem proof_inr_inst {A B : S.Ty} (a : Tm S ε [X] B) :
    (Tm.inr (A := A) a).inst v = .inr (a.inst v) := rfl

@[local tmnorm] theorem proof_case_inst {A B C : S.Ty} (a : Tm S ε [X] (.sum A B)) (b : Tm S ε [A, X] C)
    (c : Tm S ε [B, X] C) :
    (Tm.case a b c).inst v
      = .case (a.inst v) (b.subst (Subst.one v).lift) (c.subst (Subst.one v).lift) := rfl

@[local tmnorm] theorem proof_abort_inst {A : S.Ty} (a : Tm S ε [X] .zero) :
    (Tm.abort (A := A) a).inst v = .abort (a.inst v) := rfl

@[local tmnorm] theorem proof_iter_inst {A B : S.Ty} (a : Tm S .imp [X] A) (b : Tm S .imp [A, X] (.sum B A)) :
    (Tm.iter a b).inst v = .iter (a.inst v) (b.subst (Subst.one v).lift) := rfl

end Formers

section Proj

variable {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty}

@[local tmnorm] theorem proof_pr₁_subst (a : Tm S ε Γ (.prod A B)) (σ : Subst Γ Δ) :
    (pr₁ a).subst σ = pr₁ (a.subst σ) := by
  simp only [pr₁, Tm.subst, Subst.lift, Tm.ren, Tm.up, Ren.wk]

@[local tmnorm] theorem proof_pr₂_subst (a : Tm S ε Γ (.prod A B)) (σ : Subst Γ Δ) :
    (pr₂ a).subst σ = pr₂ (a.subst σ) := by
  simp only [pr₂, Tm.subst, Subst.lift, Tm.up]

@[local tmnorm] theorem proof_pr₁_ren (a : Tm S ε Γ (.prod A B)) (ρ : Ren Γ Δ) :
    (pr₁ a).ren ρ = pr₁ (a.ren ρ) := rfl

@[local tmnorm] theorem proof_pr₂_ren (a : Tm S ε Γ (.prod A B)) (ρ : Ren Γ Δ) :
    (pr₂ a).ren ρ = pr₂ (a.ren ρ) := rfl

@[local tmnorm] theorem proof_pr₁_inst {X : S.Ty} (a : Tm S ε [X] (.prod A B)) (v : Tm S .pure Γ X) :
    (pr₁ a).inst v = pr₁ (a.inst v) :=
  proof_pr₁_subst a _

@[local tmnorm] theorem proof_pr₂_inst {X : S.Ty} (a : Tm S ε [X] (.prod A B)) (v : Tm S .pure Γ X) :
    (pr₂ a).inst v = pr₂ (a.inst v) :=
  proof_pr₂_subst a _

@[local tmnorm] theorem proof_pr₁_up (v : Tm S .pure Γ (.prod A B)) : (pr₁ v).up (ε := ε) = pr₁ v.up := by
  simp only [pr₁, Tm.up]

@[local tmnorm] theorem proof_pr₂_up (v : Tm S .pure Γ (.prod A B)) : (pr₂ v).up (ε := ε) = pr₂ v.up := by
  simp only [pr₂, Tm.up]

end Proj

end Tm

namespace PEqv

attribute [local tmnorm] Tm.proof_pr₁_subst Tm.proof_pr₂_subst Tm.proof_pr₁_up Tm.proof_pr₂_up

variable {Γ : Ctx S}

theorem proof_pr₁_pair {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    PEqv (pr₁ (pair v w)) v := by
  have h := Eqv.pair_beta_pure v w (.var (.s .z))
  simpa only [PEqv, pr₁, Tm.up, Tm.subst₂, Tm.subst, Subst.cons, Subst.id] using h

theorem proof_pr₂_pair {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    PEqv (pr₂ (pair v w)) w := by
  have h := Eqv.pair_beta_pure v w (.var .z)
  simpa only [PEqv, pr₂, Tm.up, Tm.subst₂, Tm.subst, Subst.cons] using h

theorem proof_pair_eta {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) : PEqv (pair (pr₁ v) (pr₂ v)) v := by
  have h := Eqv.letpair_eta_pure v
    (pair (pr₁ (var .z)) (pr₂ (var .z)) : Tm S .imp (.prod A B :: Γ) (.prod A B))
  have e₁ := proof_pr₁_pair (var (.s .z) : Tm S .pure (B :: A :: Γ) A) (var .z)
  have e₂ := proof_pr₂_pair (var (.s .z) : Tm S .pure (B :: A :: Γ) A) (var .z)
  simp only [PEqv, tmnorm] at e₁ e₂
  simp only [Subst.pair, tmnorm] at h
  simp only [PEqv, tmnorm]
  exact h.symm.trans ((Eqv.letpair_congr (.refl _) (.pair_congr e₁ e₂)).trans (.pair_eta v.up))

end PEqv

end SSA
