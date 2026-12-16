module

public import Silmaril.SSA.DataImplementation.Syntax.Defs

public section

namespace SSA.Ref.DataImplementation.Values.Proofs

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}

section Target

variable {Γ Δ : Ctx T} {l k : T.LTy} {A B : T.Ty} (c : Call J A B)
  (v : Tm T .pure Γ A) (r : RTm J (B :: Γ) l .reg)

private theorem call_ren (ρ : Ren Γ Δ) :
    (c.run v r).ren ρ = c.run (v.ren ρ) (r.ren ρ.lift) := by
  cases c <;> simp only [Call.run, RTm.ren, subst_renR, argument_renR]

private theorem call_subst (σ : Subst Γ Δ) :
    (c.run v r).subst σ = c.run (v.subst σ) (r.subst σ.lift) := by
  cases c <;> simp only [Call.run, RTm.subst, subst_comp, argument_comp]

private theorem call_ssubst (θ : RTm J Γ k (.lab l)) :
    (c.run v r).ssubst θ = c.run v (r.ssubst θ.wk) := by
  cases c <;> rfl

private theorem new_ren (h : B = .base J.loc) (ρ : Ren Γ Δ) :
    (newAt h r).ren ρ = newAt h (r.ren ρ.lift) := by subst B; rfl

private theorem new_subst (h : B = .base J.loc) (σ : Subst Γ Δ) :
    (newAt h r).subst σ = newAt h (r.subst σ.lift) := by subst B; rfl

private theorem new_ssubst (h : B = .base J.loc) (θ : RTm J Γ k (.lab l)) :
    (newAt h r).ssubst θ = newAt h (r.ssubst θ.wk) := by subst B; rfl

end Target

variable (V : Values F I J) (C : Calls F J) {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

theorem assn_ren (P : Assn I Γ) (ρ : Ren Γ Δ) :
    V.assn (P.ren ρ) = (V.assn P).ren (F.ren ρ) :=
  assn_ext fun γ => congrArg P.sat (V.renEnv ρ γ).symm

theorem assn_substS (P : Assn I Γ) (σ : Subst Γ Δ) :
    V.assn (P.substS σ) = (V.assn P).substS (F.sub σ) :=
  assn_ext fun γ => congrArg P.sat (V.substEnv σ γ).symm

theorem term_ren (t : RTm I Γ l p) (ρ : Ren Γ Δ) :
    V.term C (t.ren ρ) = (V.term C t).ren (F.ren ρ) := by
  induction t generalizing Δ <;>
    simp only [RTm.ren, term, F.value_ren, assn_ren, call_ren, new_ren, F.ren_lift, *]

theorem term_subst (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    V.term C (t.subst σ) = (V.term C t).subst (F.sub σ) := by
  induction t generalizing Δ <;>
    simp only [RTm.subst, term, F.value_subst, assn_substS, call_subst, new_subst, F.sub_lift, *]

theorem term_ssubst (t : RTm I Γ l p) (θ : RTm I Γ k (.lab l)) :
    V.term C (t.ssubst θ) = (V.term C t).ssubst (V.term C θ) := by
  induction t generalizing k <;>
    simp only [RTm.ssubst, term, call_ssubst, new_ssubst, RTm.wk, term_ren, F.ren_wk, *]

end SSA.Ref.DataImplementation.Values.Proofs
