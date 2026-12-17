module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Context.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Adequacy.Thms
public import Silmaril.SSA.Refinement.Outer.Runs.Thms

/-! Use the switched derivation, checking all obligations at the same run equality. -/

public section

namespace SSA.Refinement.ClosedOverPlus.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open SSA.Ref (CRuleD16)
open SSA.RunOrder.Ref (CDerOn CCtxDer)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W Mem : Type} [NomSepAlg A W] [NomSepAlg A Mem] {I : Model A 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} (R : SSA.RAV.Over I.Mt Mem)
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

-- The semantic equality includes validity. Reserve exactly the names of
-- the environment and owned part. The comparison can enlarge this reserve.
private theorem at_input (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (eq : CEqReg (eqPoolR (T := T) R) L r r' P) (γ : I.env Γ) {h : W} {o : Obs}
    (hp : (((h, emp), o) : LPart A W T.Fml) ∈ P.sat γ)
    {V : RA.View A} {m : Mem} (hc : R.CurAt V h m) :
    closed R (r.den γ) V m = closed R (r'.den γ) V m ∧ closed R (r.den γ) V m ≠ none := by
  obtain ⟨hv, hv', e⟩ := (ceqReg_poolR_iff _ _ _ _).mp eq
  obtain ⟨lr, rl⟩ := poolEqAtR_iff_le.mp e
  let D : Finset A := supp γ ∪ supp ((h, emp) : Part A W T.Fml)
  have order : Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) (h, emp) :=
    ⟨lr.leR hv hv' γ _ hp D Finset.subset_union_left Finset.subset_union_right,
      rl.leR hv' hv γ _ hp D Finset.subset_union_left Finset.subset_union_right⟩
  exact ⟨equiv (Model.mt_not_blocked h0) order hc,
    fun bad => ClosedOver.not_faults order.1.valid hc ((erased_eq_none_iff R).mp bad)⟩

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (he : 𝓔.ActValid)
  (ha : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {u v : CTm T Γ ξ l .reg} {P : CAssn T Γ},
    Ax L u v P → CValidReg L u P → CValidReg L v P → TEqAt L u v P)
  {b : Bool} {Rl : Bool → CRuleD16 → Prop}
  (hu : b = true → Rl true .fixUnif → (eqPoolR (T := T) R).Unif)

section General

include h0 hs he ha hu

-- The SC machine laws come from Over. No satisfaction or determinacy
-- assumption is transported from the old four-observation equality.
private theorem sound (d : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg b L r r' P)) :
    CEqReg (eqPoolR (T := T) R) L r r' P := by
  have e := mach_equivariant_of_over R
  have i := mach_noInvent_of_over R
  have a := mach_localAct_of_over R
  cases b with
  | false =>
    exact SSA.RunOrder.Ref.CDerOn.eq_sound_poolR_inner e i R.sc_w1 h0 a hs he @ha
      (j := .reg L r r' P) d
  | true =>
    exact SSA.RunOrder.Ref.CDerOn.eq_sound_poolR_thr e i R.sc_w1 a hs he @ha
      (fun _ => SSA.RunOrder.Ref.sat_eqPoolR_ra R @ha h0)
      (fun _ => Guarded.poolR_detSound e i R.sc_w1 a h0) (hu rfl) (j := .reg L r r' P) d

theorem equation (d : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg b L r r' P)) :
    CtxEq R T.sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', eq⟩ := (ceqReg_poolR_iff _ _ _ _).mp (sound R h0 hs he @ha hu d)
  exact ctxEq R (Model.mt_not_blocked h0) T.sem_smul hv.has hv'.has (eq.equivR hv hv')

variable {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'}
  {C : CCtx T Γ ξ l Γ' ξ' l' .reg} {P' : CAssn T Γ'} {K : Bool → CRuleD16 → Prop}

theorem plug (d : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg b L r r' P))
    (ct : CCtxDer Sg.lift 𝓔 Ax K L P (.reg L' C P')) (γ : I.env Γ') {h : W} {o : Obs}
    (hp : (((h, emp), o) : LPart A W T.Fml) ∈ P'.sat γ)
    {V : RA.View A} {m : Mem} (hc : R.CurAt V h m) :
    closed R ((C.plug r).den γ) V m = closed R ((C.plug r').den γ) V m ∧
      closed R ((C.plug r).den γ) V m ≠ none := by
  have e := mach_equivariant_of_over R
  have i := mach_noInvent_of_over R
  have a := mach_localAct_of_over R
  have eq : CEqReg (eqPoolR (T := T) R) L' (C.plug r) (C.plug r') P' :=
    SSA.RunOrder.Ref.CCtxDer.sound_of e i R.sc_w1 a hs
      (fun _ dj => SSA.RunOrder.Ref.CDerOn.safe_any e i R.sc_w1 a hs he @ha dj)
      _ (sound R h0 hs he @ha hu d) ct
  exact at_input R h0 eq γ hp hc

end General

section Standard

open SSA.Designated.SC.Std

variable {Δ : Ctx SSA.Std.sigD16} {ζ : Comp Δ} {k : SSA.Std.sigD16.LTy}
  {L₀ : LTyR (thr A).parts Δ k} {t t' : CTm (thr A) Δ ζ k .reg} {P₀ : CAssn (thr A) Δ}

variable {Δ' : Ctx SSA.Std.sigD16} {ζ' : Comp Δ'} {k' : SSA.Std.sigD16.LTy}
  {L₁ : LTyR (thr A).parts Δ' k'} {C₁ : CCtx (thr A) Δ ζ k Δ' ζ' k' .reg} {P₁ : CAssn (thr A) Δ'}
  {K : Bool → CRuleD16 → Prop}

/-- Worked SC reflection. Lift the whole framed heap for a syntactic test of
the standard calculus. Both SC observations agree and are nonfaulting. -/
theorem standard_plug_sc (noUnif : b = true → ¬ Rl true .fixUnif)
    (d : CDerOn (specs A).lift (eff A) (ax A) Rl (.eqReg b L₀ t t' P₀))
    (ct : CCtxDer (specs A).lift (eff A) (ax A) K L₀ P₀ (.reg L₁ C₁ P₁))
    (γ : (model A).env Δ') {h g w : Heap A} {o : Obs}
    (hp : (((h, emp), o) : LPart A (Heap A) (thr A).Fml) ∈ P₁.sat γ) (hj : Join h g w) :
    let left := run (St.init (Tree.forget ((C₁.plug t).den γ)))
    let right := run (St.init (Tree.forget ((C₁.plug t').den γ)))
    (model A).Mt.withSched.outPlus left w = (model A).Mt.withSched.outPlus right w ∧
      (model A).Mt.withSched.outPlus left w ≠ none := by
  let R := SSA.RAV.overT A
  have hc : R.CurAt (R.vlift w) h (R.lift w) :=
    R.curAt_of_whole (R.cur_lift w) (by rw [R.erase_lift]; exact Sub.of_join_left hj)
  obtain ⟨same, left⟩ := plug R not_blocked specs_valid (eff_actValid A)
    (fun a hv hv' => teqAt_ax a hv hv') (fun hb h => (noUnif hb h).elim) d ct γ hp hc
  have nl := mt (erased_eq_none_iff R).mpr left
  have nr := mt (erased_eq_none_iff R).mpr (same ▸ left)
  unfold closed at same left
  rw [erase_of_not_faults R nl, erase_of_not_faults R nr, R.erase_lift] at same
  rw [erase_of_not_faults R nl, R.erase_lift] at left
  exact ⟨same, left⟩

end Standard

end SSA.Refinement.ClosedOverPlus.Proofs
