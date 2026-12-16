module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqTEqCtx.Thms
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Thms
import Silmaril.SSA.Refinement.RunOrder.Pool.Thms

/-!
# SC scheduler outcomes in typed contexts

Neel Krishnaswami, *ssa-v2*, concurrent refinement §§4.6, 4.13 and
theorems P6, T3. These corollaries use his operation specifications and
run equality at `db2bf41d`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.ScheduledContexts

open Designated Designated.Ref Designated.SC Specified.Ref
open Nom SepAlg ClosedOutcomes
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}

section Model

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 A W)
  (hL : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r s : CTm T Γ ξ l .reg} {P : CAssn T Γ}

include h0 in
/-- Typed segment equality suffices at the hole, even if the context forks. -/
theorem of_teq (he : TEqAt L r s P) : CEqReg (EqSem.poolR T hE hI hW hL) L r s P :=
  fun γ q hp D hd hq => ⟨(he γ q hp D hd hq).unfold.safe, (he.symm γ q hp D hd hq).unfold.safe,
    (he γ q hp D hd hq).equivR hW (Model.mt_persAct hL hW) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW) T.sem_smul (Model.mt_not_blocked h0) (monotone_namesPost _) monotone_const⟩

/-- Congruence for any context rule set. No assumption of action progress
or of outer soundness for that rule set is needed. -/
theorem plug {G : Specs I.toInterpretation} {E : CEffAlg T} {Ax : CAx T}
    (hg : ∀ f, (G.sp f).Valid (G.fresh f)) (heff : E.ActValid)
    (hax : ∀ {Δ : Ctx S} {η : Comp Δ} {k : S.LTy} {K : LTyR T.parts Δ k}
      {u v : CTm T Δ η k .reg} {Q : CAssn T Δ},
      Ax K u v Q → CValidReg K u Q → CValidReg K v Q → TEqAt K u v Q)
    {R : Bool → SSA.Ref.CRuleD16 → Prop} {J : CCtxJ T Γ ξ l}
    (he : CEqReg (EqSem.poolR T hE hI hW hL) L r s P)
    (hc : Specified.Ref.CCtxDer G.lift E Ax R L P J) :
    (J.eq r s).Holds (EqSem.poolR T hE hI hW hL) :=
  Specified.Ref.CCtxDer.sound_of hE hI hW hL hg
    (fun _ hj => Specified.Ref.CDerOn.safe_any hE hI hW hL hg heff hax hj) _ he hc

variable (γ : I.env Γ) {h f w : W} {o : Obs}
  (hp : (((h, emp), o) : LPart A W T.Fml) ∈ P.sat γ) (hj : Join h f w)

include h0 hp hj in
/-- Interpret a one-way choice comparison at a token-free start in any frame.
The observed set distinguishes blocking from divergence. -/
theorem subset_of_choice (he : CEqReg (EqSem.poolR T hE hI hW hL) L (CTm.choice r s) s P) :
    .fault ∉ observed I.Mt (r.den γ) w ∧ .fault ∉ observed I.Mt (s.den γ) w ∧
      observed I.Mt (r.den γ) w ⊆ observed I.Mt (s.den γ) w :=
  let le := ((ceqReg_poolR_le_iff' hE hI hW h0 hL).mp he).2.2 γ _ hp _
    Finset.subset_union_left Finset.subset_union_right
  outcomes_subset (Model.mt_equivariant hE) (Model.mt_noInvent hI hW) hW (Model.mt_not_blocked h0)
    (RunOrder.of_leR le) le.valid' hj

include h0 hp hj in
/-- Adequacy of run equality for the scheduler, including possible blocking. -/
theorem eq_of_poolR (he : CEqReg (EqSem.poolR T hE hI hW hL) L r s P) :
    .fault ∉ observed I.Mt (r.den γ) w ∧ observed I.Mt (r.den γ) w = observed I.Mt (s.den γ) w :=
  let e := (he γ _ hp _ Finset.subset_union_left Finset.subset_union_right).2.2
  outcomes_eq (Model.mt_equivariant hE) (Model.mt_noInvent hI hW) hW (Model.mt_not_blocked h0)
    ⟨RunOrder.of_leR e.1, RunOrder.of_leR e.2⟩ e.1.valid' hj

end Model

section Standard

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 sigD16)
open _root_.SSA.Designated.SC.Std

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {r s : CTm (thr A) Γ ξ l .reg} {P : CAssn (thr A) Γ}
  {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- Any derived inner region equation for the lifted standard specifications. -/
theorem inner_std (he : Specified.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqReg false L r s P)) :
    CEqReg (poolEqR A) L r s P :=
  of_teq equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked
    (Specified.SC.Std.CEq.teqAt_std_inner he)

/-- Standard SC contextual adequacy. The context may use either effect rule. -/
theorem observed_ctx_std (he : CEqReg (poolEqR A) L r s P)
    {Δ : Ctx sigD16} {η : Comp Δ} {k : sigD16.LTy} {K : LTyR (thr A).parts Δ k}
    {C : CCtx (thr A) Γ ξ l Δ η k .reg} {Q : CAssn (thr A) Δ}
    (hc : Specified.Ref.CCtxDer (specs A).lift (eff A) (ax A) R L P (.reg K C Q))
    (γ : (model A).env Δ) {h f w : Heap A} {o : Obs}
    (hp : (((h, emp), o) : LPart A (Heap A) (thr A).Fml) ∈ Q.sat γ) (hj : Join h f w) :
    .fault ∉ observed (model A).Mt ((C.plug r).den γ) w ∧
      observed (model A).Mt ((C.plug r).den γ) w = observed (model A).Mt ((C.plug s).den γ) w :=
  eq_of_poolR equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked γ hp hj
    (plug equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid A)
      (fun a hu hv => teqAt_ax a hu hv) he hc)

end Standard

end SSA.Refinement.ScheduledContexts
