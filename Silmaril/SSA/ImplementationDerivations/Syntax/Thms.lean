module

public import Silmaril.SSA.ImplementationDerivations.Syntax.Defs
import Silmaril.Proofs.SSA.ImplementationDerivations.Syntax

/-! Structural laws of substitution into Krishnaswami's threaded terms. -/

public section

namespace SSA.Ref.ImplementationDerivations

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {B : Runtime I} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

/-- The runtime change is the ordinary H4 model, with the choice primitive kept. -/
theorem Runtime.atomic_model (F : ImplementationMaps.Syntax I) (keep : F.body I.sched.ch.kind = none) :
    (Runtime.atomic F keep).model = ImplementationMaps.reduct F keep := rfl

variable (F : Translation T B)

theorem Translation.subst (t : CTm T Γ l p) (σ : Subst Γ Δ) :
    F.term (t.subst σ) = (F.term t).subst σ :=
  Proofs.subst F t σ

theorem Translation.ren (t : CTm T Γ l p) (ρ : Ren Γ Δ) :
    F.term (t.ren ρ) = (F.term t).ren ρ :=
  Proofs.ren F t ρ

/-- The implementation binds its own return label. Substitution for the
caller's stoup occurs in the continuation only. -/
theorem Translation.ssubst (t : CTm T Γ l p) (θ : CTm T Γ k (.lab l)) :
    F.term (t.ssubst θ) = (F.term t).ssubst (F.term θ) :=
  Proofs.ssubst F t θ

/-- Locality for the two movement laws of fork. -/
theorem Translation.local_term (bodies : ∀ f c, F.body f = some c → c.Local)
    {t : CTm T Γ l p} (ht : t.Local) : (F.term t).Local :=
  Proofs.local_term F bodies ht

theorem Runtime.val (T : ThrModel I) (B : Runtime I) {A} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    B.model.val v γ = I.val v γ :=
  ((B.threads T).val_eq v γ).symm.trans (T.val_eq v γ)

theorem Runtime.assertion_ren (T : ThrModel I) (B : Runtime I) (P : Assn I Γ) (ρ : Ren Γ Δ) :
    B.assertion (P.ren ρ) = (B.assertion P).ren ρ := by
  rw [← Assn.substS_ofRen, Proofs.assertion_subst T, Assn.substS_ofRen]

theorem Runtime.assertion_subst (T : ThrModel I) (B : Runtime I) {A} (P : Assn I (A :: Γ))
    (v : Tm S .pure Γ A) : B.assertion (P.subst v) = (B.assertion P).subst v :=
  ImplementationMaps.assn_ext fun γ => congrArg (fun x => P.sat (γ, x)) (B.val T v γ).symm

end SSA.Ref.ImplementationDerivations
