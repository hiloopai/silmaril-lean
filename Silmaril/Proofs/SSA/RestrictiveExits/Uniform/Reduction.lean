module

public import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Compose
public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Uniform.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (BasicEq)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {E : CEffAlg T} {Ax : CAx T} {b : Bool}

open RestrictiveExits.Proofs (lab lab_self lab_fix slet_in lam_in app_in let_in pair_in case_in)

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}

-- The basic calculus handles each value change. Split it off after the
-- recursive congruence, working backwards from the target's admission.
private theorem finish {P : CAssn T Γ} {r s t : Reg S Γ l}
    (d : Admits Sg B L (t.emb T) P) (a : BasicEq t s)
    (e : CDer Sg E Ax (.eqReg b L (r.emb T) (s.emb T) P)) :
    CDer Sg E Ax (.eqReg b L (r.emb T) (t.emb T) P) :=
  .transReg e (.symmReg (lift a d))

theorem derive (hyp : LoopS8 Sg E Ax b) (a : LEqv u v) (d : Admits Sg B L (u.emb T) M) :
    CEq Sg E Ax b (equation L u v M) := by
  induction a with
  | refl => exact lift (.refl (by decide) _) d
  | @symm _ _ p _ _ a ih =>
    cases p with
    | reg => exact .symmReg (ih (transfer a.symm d))
    | lab _ => exact .symmLab (ih (transfer a.symm d))
  | @trans _ _ p _ _ _ a _ ih ik =>
    cases p with
    | reg => exact .transReg (ih d) (ik (transfer a d))
    | lab _ => exact .transLab (ih d) (ik (transfer a d))
  | fst_congr _ ih => exact restrictLab d (.congFst (ih (lab_self Sg B L _)))
  | snd_congr _ ih => exact restrictLab d (.congSnd (ih (lab_self Sg B L _)))
  | pair_congr _ _ ih ik =>
    cases M with
    | prod _ _ => exact .congPair (ih (fun γ x => d γ (.inl x))) (ik (fun γ x => d γ (.inr x)))
  | fix_congr _ _ ih ik =>
    exact restrictLab d (.congFix (ih (lab_self Sg B L _)) (ik (lab_fix Sg B L _ _)))
  | @slet_congr _ _ _ p _ _ _ _ _ _ ih ik =>
    cases p with
    | reg => exact .congSletReg (ih (lab_self Sg B L _)) (ik (slet_in d))
    | lab _ => exact .congSletLab (ih (lab_self Sg B L _)) (ik (slet_in d))
  | lam_congr _ ih =>
    cases M with | arr _ _ φ => exact .congLam φ (ih (lam_in d))
  | app_congr a hv ih =>
    refine finish (transfer (.app_congr a hv) d) (.app_congr (by decide) (.refl (by decide) _) hv.symm) ?_
    exact .eqConseq (.congApp (ih (lab_self Sg B L _)) _) (app_in _ _ d)
  | let_congr hv a ih =>
    exact finish (transfer (.let_congr hv a) d) (.let_congr (by decide) hv.symm (.refl (by decide) _))
      (.congLet (ih (let_in d)))
  | op_congr f hv a ih =>
    refine finish (transfer (.op_congr f hv a) d) (.op_congr (by decide) f hv.symm (.refl (by decide) _)) ?_
    apply prefixOp a d
    exact .congLam .none (ih (lam_in (lab_self Sg B L _)))
  | letpair_congr hv a ih =>
    exact finish (transfer (.letpair_congr hv a) d) (.letpair_congr (by decide) hv.symm (.refl (by decide) _))
      (.congLetpair (ih (pair_in d)))
  | case_congr hv a e ih ik =>
    exact finish (transfer (.case_congr hv a e) d)
      (.case_congr (by decide) hv.symm (.refl (by decide) _) (.refl (by decide) _))
      (.congCase (ih (case_in d).1) (ik (case_in d).2))
  | abort_congr hv => exact lift (.abort_congr (by decide) hv) d
  | fix_unif s h t u hp a ih => exact loop hyp s h t u hp a (fun e => ih e) d
  | _ => refine lift (basic ?_) d; rule_by_tag SSA.LAx

-- Region S8 alone suffices: η-expand a label down to the individual
-- arrows, each of which can be tested by a jump with a fresh variable.
theorem labels (hyp : RegionS8 Sg E Ax b) {s t : Lbl S Γ l k} {N : LTyR T.parts Γ k}
    (a : LEqv s t) (d : Admits Sg B L (s.emb T) N) :
    CDer Sg E Ax (.eqLab b L (s.emb T) (t.emb T) N) := by
  induction N with
  | top =>
    exact .transLab (lift (basic (.top_eta s)) d) (.symmLab (lift (basic (.top_eta t)) (transfer a d)))
  | prod _ _ ih ik =>
    have h₁ := ih (.fst_congr a) (fun γ x => d γ (.inl x))
    have h₂ := ik (.snd_congr a) (fun γ x => d γ (.inr x))
    exact .transLab (lift (.symm (by decide) (basic (.pair_eta s))) d)
      (.transLab (.congPair h₁ h₂) (.symmLab (lift (.symm (by decide) (basic (.pair_eta t))) (transfer a d))))
  | arr A P φ =>
    have ds := (admits_iff (basic (.arr_eta s))).mpr d
    have dt := (admits_iff (basic (.arr_eta t))).mpr (transfer a d)
    have e := hyp (.app_congr a.wk (.refl (.var .z))) (type_reg (lam_in ds)) (type_reg (lam_in dt))
    exact .transLab (.symmLab (lift (basic (.arr_eta s)) ds))
      (.transLab (.congLam φ e) (lift (basic (.arr_eta t)) dt))

theorem necessary (hyp : RegionS8 Sg E Ax b) : LoopS8 Sg E Ax b := by
  intro Γ k m n h t u K M B hp a domain _
  exact labels hyp (.fix_unif .stoup h t u hp a) (fun γ => (domain γ).le)

end Silmaril.SSA.RestrictiveExits.Uniform.Arguments
