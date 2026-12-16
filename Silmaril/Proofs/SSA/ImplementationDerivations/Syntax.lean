module

public import Silmaril.SSA.ImplementationDerivations.Syntax.Defs

/-! Substitution at both binders and locality of substituted action bodies. -/

public section

namespace SSA.Ref.ImplementationDerivations.Proofs

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {B : Runtime I} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {f : S.EOp} (b : Option (Body T f)) (v : Tm S .pure Γ (S.esrc f))
  (r : CTm T (S.etrg f :: Γ) l .reg)

private theorem call_subst (σ : Subst Γ Δ) :
    (call b v r).subst σ = call b (v.subst σ) (r.subst σ.lift) := by
  cases b <;> simp only [call, CTm.subst, CTm.subst_subst, ImplementationMaps.argument_comp]

private theorem call_ssubst (θ : CTm T Γ k (.lab l)) :
    (call b v r).ssubst θ = call b v (r.ssubst θ.wk) := by
  cases b <;> rfl

private theorem env_eq (T : ThrModel I) (σ : Subst Γ Δ) (δ : I.env Δ) :
    I.substEnv σ δ = B.model.substEnv σ δ :=
  (T.substEnv_eq σ δ).symm.trans ((B.threads T).substEnv_eq σ δ)

theorem assertion_subst (T : ThrModel I) (P : Assn I Γ) (σ : Subst Γ Δ) :
    B.assertion (P.substS σ) = (B.assertion P).substS σ :=
  ImplementationMaps.assn_ext fun δ => congrArg P.sat (env_eq T σ δ)

private theorem formula_subst (P : FmlIn T Γ) (σ : Subst Γ Δ) :
    B.formula (P.subst σ) = (B.formula P).subst σ :=
  FmlIn.ext' (fun δ => congrArg P.at (env_eq T σ δ)) rfl

variable (F : Translation T B)

theorem subst (t : CTm T Γ l p) (σ : Subst Γ Δ) :
    F.term (t.subst σ) = (F.term t).subst σ := by
  induction t generalizing Δ <;>
    simp only [CTm.subst, Translation.term, call_subst, assertion_subst T, formula_subst, *]

theorem ren (t : CTm T Γ l p) (ρ : Ren Γ Δ) : F.term (t.ren ρ) = (F.term t).ren ρ := by
  rw [← CTm.subst_ofRen, subst, CTm.subst_ofRen]

theorem ssubst (t : CTm T Γ l p) (θ : CTm T Γ k (.lab l)) :
    F.term (t.ssubst θ) = (F.term t).ssubst (F.term θ) := by
  induction t generalizing k <;> simp only [CTm.ssubst, Translation.term, call_ssubst, CTm.wk, ren, *]

theorem local_term (bodies : ∀ f c, F.body f = some c → c.Local)
    {t : CTm T Γ l p} (ht : t.Local) : (F.term t).Local := by
  induction t
  case op f v r ih =>
    unfold Translation.term
    cases hb : F.body f with
    | none => exact ih ht
    | some c => exact ⟨ih ht, (bodies f c hb).subst _⟩
  all_goals simp only [CTm.Local, Translation.term] at *
  all_goals tauto

end SSA.Ref.ImplementationDerivations.Proofs
