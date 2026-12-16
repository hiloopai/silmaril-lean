module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Loop

/-! # Lift full label equality at inductively admitted inputs -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open Uniform.Arguments (basic)
open ConcurrentSyntax (BasicEq)
variable {B : sig.Ty} {b : Bool}
variable {L : LTyR (thr 𝔸).parts Γ l} {M : Refinement (thr 𝔸) Γ p} {u v : LTm sig Γ l p}

-- The basic calculus handles each value change. Split it off after the
-- recursive congruence, working backwards from the target's admission.
private theorem finish {P : CAssn T Γ} {r s t : Reg sig Γ l}
    (d : Admitted (specs 𝔸) B L t P) (a : BasicEq t s)
    (e : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L (r.emb T) (s.emb T) P)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L (r.emb T) (t.emb T) P) :=
  .transReg e (.symmReg (liftBasic a d))

theorem derive (a : LEqv u v) (d : Admitted (specs 𝔸) B L u M) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (equation L u v M) := by
  induction a with
  | refl => exact liftBasic (.refl (by decide) _) d
  | @symm _ _ p _ _ a ih =>
    cases p with
    | reg => exact .symmReg (ih (transfer a.symm d))
    | lab _ => exact .symmLab (ih (transfer a.symm d))
  | @trans _ _ p _ _ _ a _ ih ik =>
    cases p with
    | reg => exact .transReg (ih d) (ik (transfer a d))
    | lab _ => exact .transLab (ih d) (ik (transfer a d))
  | fst_congr _ ih => exact restrictLab d (.congFst (ih (lab_self (specs 𝔸) B L _)))
  | snd_congr _ ih => exact restrictLab d (.congSnd (ih (lab_self (specs 𝔸) B L _)))
  | pair_congr _ _ ih ik =>
    cases M with
    | prod _ _ => exact .congPair (ih (fun γ x => d γ (.inl x))) (ik (fun γ x => d γ (.inr x)))
  | fix_congr _ _ ih ik =>
    exact restrictLab d (.congFix (ih (lab_self (specs 𝔸) B L _)) (ik (lab_fix (specs 𝔸) B L _ _)))
  | @slet_congr _ _ _ p _ _ _ _ _ _ ih ik =>
    cases p with
    | reg => exact .congSletReg (ih (lab_self (specs 𝔸) B L _)) (ik (slet_in d))
    | lab _ => exact .congSletLab (ih (lab_self (specs 𝔸) B L _)) (ik (slet_in d))
  | lam_congr _ ih =>
    cases M with | arr _ _ φ => exact .congLam φ (ih (lam_in d))
  | app_congr a hv ih =>
    refine finish (transfer (.app_congr a hv) d) (.app_congr (by decide) (.refl (by decide) _) hv.symm) ?_
    exact .eqConseq (.congApp (ih (lab_self (specs 𝔸) B L _)) _) (app_in _ _ d)
  | let_congr hv a ih =>
    exact finish (transfer (.let_congr hv a) d) (.let_congr (by decide) hv.symm (.refl (by decide) _))
      (.congLet (ih (let_in d)))
  | op_congr f hv a ih =>
    refine finish (transfer (.op_congr f hv a) d) (.op_congr (by decide) f hv.symm (.refl (by decide) _)) ?_
    apply prefixOp a d
    exact .congLam .none (ih (lam_in (lab_self (specs 𝔸) B L _)))
  | letpair_congr hv a ih =>
    exact finish (transfer (.letpair_congr hv a) d) (.letpair_congr (by decide) hv.symm (.refl (by decide) _))
      (.congLetpair (ih (pair_in d)))
  | case_congr hv a e ih ik =>
    exact finish (transfer (.case_congr hv a e) d)
      (.case_congr (by decide) hv.symm (.refl (by decide) _) (.refl (by decide) _))
      (.congCase (ih (case_in d).1) (ik (case_in d).2))
  | abort_congr hv => exact liftBasic (.abort_congr (by decide) hv) d
  | fix_unif s h t u hp a ih => exact loop s h t u hp a (fun e => ih e) d
  | _ => refine liftBasic (basic ?_) d; rule_by_tag SSA.LAx

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
