module

public import Silmaril.SSA.HavocDerivations.Response.Defs
import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Reducing arbitrary suffixes and frames to a single return test -/

public section

namespace SSA.HavocDerivations.Proofs

open ContextsComparison
open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q R : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {s r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

private theorem op
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.reg .part L (.op f v r) (input Q ((spec f).preAt v e) F) Fx.none) := by
  rw [input_swap] at h ⊢
  have t := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F)
    (ε := ε) .part v e h
  exact .subEffectReg .part t (Fx.le_none _)

private theorem op_eq
    (h : D (.eqReg b L.wk r s (input Q.wk ((spec f).postAt v e) F.wk))) :
    D (.eqReg b L (.op f v r) (.op f v s) (input Q ((spec f).preAt v e) F)) := by
  rw [input_swap] at h ⊢
  exact CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F) v e h

/-- All three regions are typable at the same split and weakened effect. -/
theorem typed (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.reg .part L (p.region Q f v r) (input Q ((spec f).preAt v e) F) Fx.none) := by
  have hr := UpTo.typing closed (Q := Q.wk (A := sig.etrg f)) (fun γ => hd γ.1) h
  have ha := op (L := L) (F := F) (v := v) (e := e) (Q := Q) hr
  cases p
  · exact .subEffectReg .part (UpTo.typing closed hd (op h)) (Fx.le_none _)
  · exact ha
  · exact .subEffectReg .part (UpTo.typing closed hd ha) (Fx.le_none _)

/-- Replace a typed suffix equation at any of the three placements. -/
theorem placement_congr (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.eqReg b L.wk r s (input Q.wk ((spec f).postAt v e) F.wk))) :
    D (.eqReg b L (p.region Q f v r) (p.region Q f v s) (input Q ((spec f).preAt v e) F)) := by
  have hr := UpTo.congruence closed (Q := Q.wk (A := sig.etrg f)) (fun γ => hd γ.1) h
  have ha := op_eq (L := L) (F := F) (v := v) (e := e) (Q := Q) hr
  cases p
  · exact UpTo.congruence closed hd (op_eq h)
  · exact ha
  · exact UpTo.congruence closed hd ha

theorem eta {A : sig.Ty} (t : CTm T (A :: Γ) k .reg) :
    (t.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = t := by
  rw [CTm.subst₁, ← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen,
    Subst.lift_comp_cons, Subst.comp_id]
  have i : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [i, ConcurrentSyntax.subst_id]

private theorem cut (p : Placement) :
    (p.region Q f v (response (sig.etrg f))).ssubst (.lam r) =
      p.region Q f v (.app (CTm.lam r).wk (.var .z)) := by
  cases p <;> simp only [Placement.region, CTm.havoc, response, CTm.ssubst, ← CTm.ssubst_wk]

theorem jump {μ : Mode} {A : sig.Ty} {t : CTm T Γ k (.lab (.arr A))} {P : CAssn T (A :: Γ)}
    (h : D (.lab μ L t (.arr A P Fx.none))) :
    D (.reg μ L.wk (.app t.wk (.var .z)) P Fx.none) := by
  refine .conseq μ (.app μ (h.wk_lab closed A) (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, x⟩ p hp
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hp

private theorem typed_response :
    D (.reg .part ((resultType Q f v e).star F).wk (response (sig.etrg f))
      (input Q.wk ((spec f).postAt v e) F.wk) Fx.none) := by
  rw [input_eq]
  exact jump (.stoup .part)

private theorem narrow (sub : R.Entails ((spec f).preAt v e)) :
    (input Q R F).Entails (input Q ((spec f).preAt v e) F) := by
  rintro γ _ ⟨a, u, ha, ⟨d, t, ⟨hp, ht, ho⟩, hf, j⟩, j'⟩
  exact ⟨a, u, ha, ⟨d, t, ⟨sub γ hp, ht, ho⟩, hf, j⟩, j'⟩

/-- An equation on the primitive response transports through a framed
stoup and a response-dependent, possibly threaded, suffix. -/
theorem of_response {p t : Placement}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : R.Entails ((spec f).preAt v e))
    (test : D (.eqReg b (resultType Q f v e)
      (p.region Q f v (response (sig.etrg f))) (t.region Q f v (response (sig.etrg f)))
      (liftA T (Q.star R))))
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.eqReg b L (p.region Q f v r) (t.region Q f v r) (input Q R F)) := by
  let M := (resultType Q f v e).star F
  have hr : D (.lab .part L (.lam r) M) := by
    rw [input_eq] at h
    exact .lam .part (.subEffectReg .part h (Fx.le_none _))
  have hj : D (.reg .part L.wk (.app (CTm.lam r).wk (.var .z))
      (input Q.wk ((spec f).postAt v e) F.wk) Fx.none) := by
    rw [input_eq]
    exact jump hr
  have β : D (.eqReg b L.wk (.app (CTm.lam r).wk (.var .z)) r
      (input Q.wk ((spec f).postAt v e) F.wk)) := by
    have g := CDer.arrBeta (b := b) hj ((eta r).symm ▸ h)
    rwa [eta] at g
  have entry := narrow (Q := Q) (F := F) sub
  have expand (i : Placement) :
      D (.eqReg b L (.slet (.lam r) (i.region Q f v (response (sig.etrg f))))
        (i.region Q f v r) (input Q R F)) := by
    have hj' := (typed i hd hj).conseq .part entry
    have hc := (placement_congr i hd β).eqConseq entry
    rw [← cut] at hj' hc
    have first := (typed i hd (typed_response (v := v) (e := e) (F := F))).conseq .part entry
    exact .transReg (.stoupBetaReg (.sletReg .part hr first) hj') hc
  have eq := test.eqFrameReg F
  rw [← input_eq] at eq
  exact (expand p).symmReg.transReg ((CDer.congSletReg (.reflLab hr) eq).transReg (expand t))

/-- The test with no extra frame characterizes derivability for every
frame and every partially typed suffix. No condition on the kind of
primitive or choice of the two placements is needed. -/
theorem response_iff {p t : Placement}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : R.Entails ((spec f).preAt v e)) :
    D (.eqReg b (resultType Q f v e)
      (p.region Q f v (response (sig.etrg f))) (t.region Q f v (response (sig.etrg f)))
      (liftA T (Q.star R))) ↔
    ∀ (F : CAssn T Γ) (k : sig.LTy) (L : LTyR (thr 𝔸).parts Γ k)
      (r : CTm T (sig.etrg f :: Γ) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε) →
      D (.eqReg b L (p.region Q f v r) (t.region Q f v r) (input Q R F)) := by
  constructor
  · exact fun test _ _ _ _ _ h => of_response hd sub test h
  · intro h
    have eq := h .emp _ _ _ _ typed_response
    rwa [input_eq, star_emp, resultType, LTyR.star, show (Assn.emp (I := (thr 𝔸).parts)
      (Γ := Γ)).wk (A := sig.etrg f) = .emp from rfl, star_emp] at eq

/-- At one suffix, exchange implies absorption by congruence and
idempotence. No exchange hypothesis at a doubled suffix is needed. -/
theorem past_of_exchange
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L (.op f v r) ((liftA T Q).star F) ε))
    (eq : D (.eqReg b L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r))
      ((liftA T Q).star F))) :
    D (.eqReg b L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r)))
      (.op f v (CTm.havoc Q.wk r)) ((liftA T Q).star F)) := by
  exact (UpTo.congruence closed hd eq.symmReg).transReg ((UpTo.idem closed hd h).transReg eq)

end SSA.HavocDerivations.Proofs
