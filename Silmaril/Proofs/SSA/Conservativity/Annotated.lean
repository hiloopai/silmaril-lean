module

public import Silmaril.SSA.Conservativity.Defs
import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}

theorem on_leqv {R : LRule → Prop} (h : LEqvOn R u v) : LEqv u v := by
  induction h <;> (rule_by_tag SSA.LEqv <;> assumption)

theorem leqv_on (h : LEqv u v) : LEqvOn (fun _ => True) u v := by
  induction h <;> (rule_by_tag SSA.ConcurrentSyntax.LabOn <;> first | assumption | trivial)

theorem annotated_leqv (h : Annotated Sg 𝓔 Ax L u v M) : LEqv u v := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | ax h _ _ => exact h.leqv
  | value r hv _ _ => exact LEqv.subst₁_congr r hv
  | fst _ ih => exact .fst_congr ih
  | snd _ ih => exact .snd_congr ih
  | pair _ _ ih ik => exact .pair_congr ih ik
  | lam _ _ ih => exact .lam_congr ih
  | fix _ _ ih ik => exact .fix_congr ih ik
  | app v _ ih => exact .app_congr ih (.refl v)
  | let_ v _ ih => exact .let_congr (.refl v) ih
  | letpair v _ ih => exact .letpair_congr (.refl v) ih
  | case v _ _ ih ik => exact .case_congr (.refl v) ih ik
  | op v _ _ _ ih => exact .op_congr _ (.refl v) ih
  | slet _ _ ih ik => exact .slet_congr ih ik
  | conseq _ _ ih | narrow _ _ ih | sub _ _ ih => exact ih

theorem annotated_cder (h : Annotated Sg 𝓔 Ax L u v M) : CEq Sg 𝓔 Ax b (equation L u v M) := by
  induction h with
  | @refl Γ l p L u M hu =>
    cases p with
    | reg => exact .reflReg hu.choose_spec
    | lab _ => exact .reflLab hu
  | @symm Γ l p _ _ _ _ _ ih =>
    cases p with
    | reg => exact .symmReg ih
    | lab _ => exact .symmLab ih
  | @trans Γ l p _ _ _ _ _ _ _ ih ik =>
    cases p with
    | reg => exact .transReg ih ik
    | lab _ => exact .transLab ih ik
  | @ax Γ l p _ _ _ _ h hu hv =>
    cases p with
    | reg => exact h.cder_reg hu.choose_spec hv.choose_spec
    | lab _ => exact h.cder_lab hu hv
  | value r hv h₁ h₂ => exact hv.cder_subst₁ r h₁.choose_spec h₂.choose_spec
  | fst _ ih => exact .congFst ih
  | snd _ ih => exact .congSnd ih
  | pair _ _ ih ik => exact .congPair ih ik
  | lam φ _ ih => exact .congLam φ ih
  | fix _ _ ih ik => exact .congFix ih ik
  | app v _ ih => exact .congApp ih v
  | let_ _ _ ih => exact .congLet ih
  | letpair _ _ ih => exact .congLetpair ih
  | case _ _ _ ih ik => exact .congCase ih ik
  | op v e _ _ ih => exact .congOp v e ih
  | @slet Γ l k p _ _ _ _ _ _ _ _ _ ih ik =>
    cases p with
    | reg => exact .congSletReg ih ik
    | lab _ => exact .congSletLab ih ik
  | conseq _ h ih => exact .eqConseq ih h
  | @narrow Γ l p _ _ _ _ _ _ h ih =>
    cases p with
    | reg => exact .eqNarrowReg ih h
    | lab _ => exact .eqNarrowLab ih h
  | sub _ h ih => exact .eqSubLab ih h

end SSA.Conservativity.Proofs
