module

public import Silmaril.SSA.AnnotatedTransport.Logic.Defs

/-!
# Changing the annotated logic of a thread model

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.AnnotatedTransport.Proofs

open Designated.Ref
open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

variable {E H : CEffAlg T} {G K : OpSpecs T} {Ax Ay : CAx T}
  {R : Bool → CRuleD16 → Prop}

variable (m : LogicMap G K E H Ax Ay R)

private theorem moveLaw {Ty : CJudg T E → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r s : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hc : R b .law) (h : CLaw E Ax Ty b L r s P)
    (ht : ∀ j, Ty j → CDerOn K H Ay R (m.toGrades.map j)) :
    CLaw H Ay (CDerOn K H Ay R) b L r s P := by
  cases h with
  | ax h => exact .ax (m.axioms hc h)
  | commuteRo r a p d q => exact .commuteRo r (ht _ a) (m.pred p) (ht _ d) (m.pred q)
  | _ => rule_by_tag SSA.Designated.Ref.CLaw <;> first | assumption | exact ht _ ‹_› | exact m.pred ‹_›

/-- Transport all four guarded judgements with the original rule set. -/
theorem transport {j : CJudg T E} (h : CDerOn G E Ax R j) :
    CDerOn K H Ay R (m.toGrades.map j) := by
  induction h with
  | op hc μ a v e hs hx _ ih =>
    let t : Call G _ v.lg false := ⟨a, e, _, _, hs, hx, fun h => nomatch h⟩
    simp only [Grades.map, m.toGrades.wk] at ih
    exact Fits.reg (fresh := false) hc (m.typing (fresh := false) hc t)
      (m.effect (fresh := false) hc t _) ih
  | opFresh hc μ a v e hf hs hx _ ih =>
    let t : Call G _ v.lg true := ⟨a, e, _, _, hs, hx, fun _ => hf⟩
    simp only [Grades.map, m.toGrades.wk] at ih
    exact Fits.reg (fresh := true) hc (m.typing (fresh := true) hc t)
      (m.effect (fresh := true) hc t _) ih
  | congOp hc a v e hs hx _ ih =>
    let t : Call G _ v.lg false := ⟨a, e, _, _, hs, hx, fun h => nomatch h⟩
    exact Fits.eqReg (fresh := false) hc (m.equation (fresh := false) hc t) ih
  | congOpFresh hc a v e hf hs hx _ ih =>
    let t : Call G _ v.lg true := ⟨a, e, _, _, hs, hx, fun _ => hf⟩
    exact Fits.eqReg (fresh := true) hc (m.equation (fresh := true) hc t) ih
  | law hc hr hs hu hv ih ih' ih'' =>
    exact .law hc (moveLaw m hc hr ih) (fun _ h => h) ih' ih''
  | det hc _ n _ d n' _ ih ih' eq =>
    exact .det hc ih (m.pred n) ih' (m.pred d) (m.pred n') eq
  | subEffectReg hc μ _ he ih => exact .subEffectReg hc μ ih (m.le he)
  | lam hc μ _ ih =>
    simpa only [Grades.map, m.fx (.inl hc)] using CDerOn.lam hc μ ih
  | app hc μ _ v hp ih =>
    exact .app hc μ ih v (by rwa [m.fx (.inr (.inl hc))])
  | thenReg hc μ _ δ ih =>
    simpa only [Grades.map, m.toGrades.seq, m.fx (.inr (.inr (.inl hc)))] using
      CDerOn.thenReg hc μ ih (m.grade δ)
  | thenLab hc μ _ δ ih =>
    simpa only [Grades.map, m.fx (.inr (.inr (.inr (.inl hc))))] using
      CDerOn.thenLab hc μ ih (m.grade δ)
  | roInv hc μ _ hp F' F hf δ ih =>
    simpa only [Grades.map, m.toGrades.seq, m.fx (.inr (.inr (.inr (.inr hc))))] using
      CDerOn.roInv hc μ ih (m.pred hp) F' F hf (m.grade δ)
  | _ =>
    first
    | rule_by_tag SSA.Lockset.Ref.CDerOn <;> assumption
    | simp only [Grades.map, m.toGrades.wk, m.toGrades.seq, m.toGrades.one, m.toGrades.join,
        m.toGrades.par, m.toGrades.observe, m.toGrades.fork, m.toGrades.joinT, m.toGrades.detach,
        m.toGrades.newlock, m.toGrades.acquire, m.toGrades.acquire1, m.toGrades.release,
        m.toGrades.destroy] at *
      rule_by_tag SSA.Lockset.Ref.CDerOn <;> assumption

end SSA.AnnotatedTransport.Proofs
