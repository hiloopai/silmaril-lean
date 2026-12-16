module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStep.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Step.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffStep.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}
  {Es : EffSem I}

section

variable (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)

include hW1 hLoc

theorem proof_eff_step {π : Pred} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {ξ' : Comp (A :: Γ)} {r : CTm T (A :: Γ) ξ' l .reg} {P' : CAssn T (A :: Γ)} {F : CAssn T Γ}
    (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c)
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : ∀ γ' : I.env (A :: Γ), ∀ q ∈ P'.sat γ', ∀ D : Finset 𝔸, supp γ' ⊆ D →
      supp q.1 ⊆ D → EffAt Es π L.wk γ' D (r.den γ') q)
    {h : W} (hh : h ∈ Pre) {D : Finset 𝔸} (hΨ : Es.Ψ π X D c h) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    EffAt Es π L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => r.den (γ, j x)) q := by
  have hs : I.Mt.Safe {emp} D c h (fun _ => Qs) :=
    Model.safe_mt hA
      (Machine.Triple.safe hW1 (fun _ h => h.persAct hW1) hA hT hQs (supports_mono hD hc) hD hh)
  have e0 : supp (𝔸 := 𝔸) q.1 = supp ((h, emp) : Part 𝔸 W T.Fml) ∪ supp f.1 :=
    part_W1 hW1 _ _ _ hjq.1
  rw [e0] at hqD
  have hcD : Supports (↑D : Set 𝔸) c := supports_mono hD hc
  -- the step alone is safe, so its ends are in the postcondition
  have hsD := Machine.Safe.safeDRev (sem := T.sem) hs (emp : Tok 𝔸 T.Fml) (fun _ => ∅)
  have h1 : I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
      (fun _ => {y : X × Part 𝔸 W T.Fml | y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs}) (fun _ => ∅) D
      (Tree.thrF c) ((h, emp) : Part 𝔸 W T.Fml) :=
    Machine.piSafe_thrFRev hcD
      ((Es.laws π).bind hcD (funSupports_retInl _) hΨ fun _ _ _ _ => (Es.laws π).ret _ _ _)
      fun D' x h' hx => hsD.segEnd_thrF hx
  have h2 := Machine.PiSafeRev.frame (Es.laws π) hW1 (Model.mt_persAct hLoc hW1) (thrGen_frame π)
    (Machine.PiSafeRev.names hW1 (Finset.union_subset_left hqD) h1) hjq.1
  have hjs : ∀ x, supp (𝔸 := 𝔸) (j x) ⊆ supp x := fun x =>
    supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => r.den (γ, j x) := fun π hπ x => by
    have h0 : π • r.den (γ, j x) = r.den (π • ((γ, j x) : I.env (A :: Γ))) :=
      CTm.den_smul π r (γ, j x)
    rw [h0]
    show r.den (π • γ, π • j x) = r.den (γ, j (π • x))
    rw [smul_eq_of_fixes_supp hπ, hj]
  unfold SC.EffAt
  refine Machine.PiSafeRev.bind (Es.laws π) hd hD
    (Machine.PiSafeRev.conseq h2 (fun _ => subset_rfl) fun _ y hy => ?_) fun D' x p' hDD hx hm => ?_
  · obtain ⟨p, -, hp⟩ := hy
    exact hp.1
  · obtain ⟨p, hp, ⟨hτ, hm⟩, hpD⟩ := hm
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D' := by
      rw [part_W1 hW1 _ _ _ hp]
      exact Finset.union_subset hpD ((Finset.union_subset_right hqD).trans hDD)
    have hp' : Join ((p.1, emp) : Part 𝔸 W T.Fml) f.1 p' := by
      have e : p = (p.1, emp) := Prod.ext rfl hτ
      rw [← e]
      exact hp
    have hsub : supp (𝔸 := 𝔸) ((γ, j x) : I.env (A :: Γ)) ⊆ D' :=
      (Finset.subset_of_eq (supp_cons γ (j x))).trans
        (Finset.union_subset (hD.trans hDD) ((hjs x).trans (supp_of_supports_ret hx)))
    have := hr (γ, j x) (p', q.2) (hlink x p.1 hm f hf (p', q.2) ⟨hp', hjq.2⟩) D' hsub hp'D
    unfold SC.EffAt at this
    rwa [postE_wk] at this

omit hW1 hLoc in
/-- The postcondition of an action is supported by the names of the environment. -/
private theorem supports_actPost {f : S.EOp} (sp : Spec I.toInterpretation f) (fr : Prop)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post (I.val v γ) (I.val e γ) q.1 ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
  refine supports_set fun π hπ q hq => ⟨?_, fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  have := sp.post_smul π _ _ q.1 q.2 hq.1
  rwa [← I.val_smul, ← I.val_smul, smul_eq_of_fixes_supp hπ] at this

/-- op and its variant for a fresh action, with any use of the postcondition. -/
private theorem op_aux (hI : I.mach.NoInvent) {f : S.EOp} (sp : Spec I.toInterpretation f)
    {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {P' : CAssn T (S.etrg f :: Γ)} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hP' : ∀ (γ : I.env Γ) (x : I.ty (S.etrg f)) (q : LPart 𝔸 W T.Fml),
      q ∈ ((liftA T (sp.postAt v.lg e)).star F.wk).sat (γ, x) →
      (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) → q ∈ P'.sat (γ, x))
    (hr : CEffReg Es L.wk r P' δ) :
    CEffReg Es L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
    have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
    rw [e1] at hjq
    have hT := (holds_act hI hW1 (m := .part) sp hsp (ro := False) (det := False) False.elim
      False.elim (I.val v.lg γ) (I.val e γ) (D₀ := supp γ)
      (Finset.union_subset (supp_val v.lg γ) (supp_val e γ))).1
    have hhD : supp (𝔸 := 𝔸) q₁.1.1 ⊆ D := by
      have e0 : supp (𝔸 := 𝔸) q.1 = supp ((q₁.1.1, emp) : Part 𝔸 W T.Fml) ∪ supp f'.1 :=
        part_W1 hW1 _ _ _ hjq.1
      rw [e0, supp_prod, NomSepAlg.supp_emp, Finset.union_empty] at hqD
      exact Finset.union_subset_left hqD
    exact proof_eff_step hW1 hLoc (P' := P') γ id (fun _ _ => rfl) (supports_act v.lg γ)
      (Machine.Acts.op (.base ⟨f, I.val v.lg γ⟩ (hLoc _))) hT
      (supports_actPost sp fr v.lg e γ)
      (fun x h hx g hg qf hj => hP' γ x qf ⟨stPart T h, g, ⟨hx.1, rfl, rfl⟩, hg, hj⟩ hx.2)
      (hr π hπδ) hpre (hgen π hπg γ _ hpre D hD hhD) hf hjq hD hqD

theorem _root_.SSA.Designated.SC.CEffReg.proof_op (hI : I.mach.NoInvent) {f : S.EOp} (sp : Spec I.toInterpretation f)
    {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffReg Es L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk) δ) :
    CEffReg Es L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  op_aux hW1 hLoc hI sp hsp v e hgen (fun _ _ _ hq _ => hq) hr

theorem _root_.SSA.Designated.SC.CEffReg.proof_opFresh (hI : I.mach.NoInvent) {f : S.EOp}
    (sp : Spec I.toInterpretation f)
    (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffReg Es L.wk r (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh) δ) :
    CEffReg Es L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  op_aux hW1 hLoc hI sp hsp v e (P' := ((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh)
    hgen (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

theorem _root_.SSA.Designated.SC.CEffReg.proof_observe {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {F : CAssn T Γ}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), (((liftA T (P.subst e)).star F).sat γ).Nonempty →
      ∀ h ∈ (P.subst e).sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp h ⊆ D → Es.Ψ π (I.ty A) D (I.observe A (P.fam γ)) h)
    (hr : CEffReg Es L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) δ) :
    CEffReg Es L (.observe A P r) ((liftA T (P.subst e)).star F) (g.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    have hne : (((liftA T (P.subst e)).star F).sat γ).Nonempty := ⟨q, hq⟩
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
    have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
    rw [e1] at hjq
    have hPe : (P.subst e).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
      fun w hw => ⟨w, emp, hw, trivial, join_emp w⟩
    have hT := (triple_observe (M₀ := I.mach) (El := TyDen I.base) hW1 (hfun γ hne) (I.val e γ)
      ((P.subst e).supports γ) hPe).1
    have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
        {q : I.ty A × W | q.2 ∈ (P.subst e).sat γ ∧ q.1 = I.val e γ} := by
      refine supports_set fun π hπ q hq =>
        ⟨Supports.smul_mem ((P.subst e).supports γ) hπ hq.1, ?_⟩
      show π • q.1 = I.val e γ
      rw [hq.2, ← I.val_smul, smul_eq_of_fixes_supp hπ]
    have hhD : supp (𝔸 := 𝔸) q₁.1.1 ⊆ D := by
      have e0 : supp (𝔸 := 𝔸) q.1 = supp ((q₁.1.1, emp) : Part 𝔸 W T.Fml) ∪ supp f'.1 :=
        part_W1 hW1 _ _ _ hjq.1
      rw [e0, supp_prod, NomSepAlg.supp_emp, Finset.union_empty] at hqD
      exact Finset.union_subset_left hqD
    exact proof_eff_step hW1 hLoc (P' := ((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) γ id
      (fun _ _ => rfl) (supports_observe P γ)
      (Machine.Acts.op (.observe (P.fam γ) (hfun γ hne))) hT hQ
      (fun x h hx g hg qf hj => by
        obtain ⟨hh, hx⟩ := hx
        have hx' : x = I.val e γ := hx
        exact ⟨⟨stPart T h, g, ⟨hh, rfl, rfl⟩, hg, hj⟩, hx'.trans (T.val_eq e γ).symm⟩)
      (hr π hπδ) hpre (hgen π hπg γ hne _ hpre D hD hhD) hf hjq hD hqD

end

end Ref

end SSA.Designated
