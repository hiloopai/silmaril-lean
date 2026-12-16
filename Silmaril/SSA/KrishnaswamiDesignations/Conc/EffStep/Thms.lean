module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStep.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Step.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EffStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffStep.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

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

/-- A step whose generator has no predicate. -/
theorem _root_.SSA.Designated.SC.CEffReg.none {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ l .reg} :
    CEffReg Es L r P (Fx.none.both δ) :=
  fun π hπ => (Fx.not_has_none π (Fx.has_both.1 hπ).1).elim

section

variable (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)

include hW1 hLoc

/-- A step of the model followed by a region.  The step has a triple from `Pre` to `Qs`, and its
tree has `Ψ_π` at the state.  A state of `Qs` at `x`, beside a part of the frame, is a part of `P'`
at `x`, and the region is `π`-safe from the parts of `P'`. -/
theorem eff_step {π : Pred} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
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
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => r.den (γ, j x)) q :=
  proof_eff_step hW1 hLoc γ j hj hc hA hT hQs hlink hr hh hΨ hf hjq hD hqD

theorem _root_.SSA.Designated.SC.CEffReg.op (hI : I.mach.NoInvent) {f : S.EOp} (sp : Spec I.toInterpretation f)
    {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffReg Es L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk) δ) :
    CEffReg Es L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_op hW1 hLoc hI sp hsp v e hgen hr

/-- op for an action whose result is fresh. -/
theorem _root_.SSA.Designated.SC.CEffReg.opFresh (hI : I.mach.NoInvent) {f : S.EOp}
    (sp : Spec I.toInterpretation f)
    (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffReg Es L.wk r (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh) δ) :
    CEffReg Es L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_opFresh hW1 hLoc hI sp hsp v e hgen hr

/-! ### The ghost steps -/

/-- observe: the `e` of the part of `P` is learnt.  `P` is functional. -/
theorem _root_.SSA.Designated.SC.CEffReg.observe {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {F : CAssn T Γ}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), (((liftA T (P.subst e)).star F).sat γ).Nonempty →
      ∀ h ∈ (P.subst e).sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp h ⊆ D → Es.Ψ π (I.ty A) D (I.observe A (P.fam γ)) h)
    (hr : CEffReg Es L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) δ) :
    CEffReg Es L (.observe A P r) ((liftA T (P.subst e)).star F) (g.both δ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_observe hW1 hLoc e hfun hgen hr

end

end Ref

end SSA.Designated
