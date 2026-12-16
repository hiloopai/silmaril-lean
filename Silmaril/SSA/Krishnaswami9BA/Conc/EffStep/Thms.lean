module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStep.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EffStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffStep.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {Es : EffSemD16 I}

/-- A step whose generator has no predicate. -/
theorem CEffReg9BA.none {P : CAssnD16 T Γ} {δ : Fx} {r : CTm9BA T Γ ξ l .reg} :
    CEffReg9BA Es L r P (Fx.none.both δ) :=
  fun π hπ => (Fx.not_has_none π (Fx.has_both.1 hπ).1).elim

section

variable (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)

include hW1 hLoc

/-- A step of the model followed by a region.  The step has a triple from `Pre` to `Qs`, and its
tree has `Ψ_π` at the state.  A state of `Qs` at `x`, beside a part of the frame, is a part of `P'`
at `x`, and the region is `π`-safe from the parts of `P'`. -/
theorem eff_step9BA {π : Pred} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {ξ' : Comp (A :: Γ)} {r : CTm9BA T (A :: Γ) ξ' l .reg} {P' : CAssnD16 T (A :: Γ)} {F : CAssnD16 T Γ}
    (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c)
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPartD16 T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : ∀ γ' : I.env (A :: Γ), ∀ q ∈ P'.sat γ', ∀ D : Finset 𝔸, supp γ' ⊆ D →
      supp q.1 ⊆ D → EffAtD16 Es π L.wk γ' D (r.den γ') q)
    {h : W} (hh : h ∈ Pre) {D : Finset 𝔸} (hΨ : Es.Ψ π X D c h) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPartD16 T h) f q) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    EffAtD16 Es π L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => r.den (γ, j x)) q :=
  proof_eff_step9BA hW1 hLoc γ j hj hc hA hT hQs hlink hr hh hΨ hf hjq hD hqD

theorem CEffReg9BA.op (hI : I.mach.NoInvent) {f : S.EOp} (sp : SpecD16 I f) {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ}
    {r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffReg9BA Es L.wk r ((liftAD16 T (sp.postAt v.lg e)).star F.wk) δ) :
    CEffReg9BA Es L (.op f v r) ((liftAD16 T (sp.preAt v.lg e)).star F) (g.both δ) :=
  proof_op_aux9BA hW1 hLoc hI sp hsp v e hgen (fun _ _ _ hq _ => hq) hr

/-- op for an action whose result is fresh. -/
theorem CEffReg9BA.opFresh (hI : I.mach.NoInvent) {f : S.EOp} (sp : SpecD16 I f)
    (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ}
    {r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffReg9BA Es L.wk r (((liftAD16 T (sp.postAt v.lg e)).star F.wk).and AssnD16.fresh) δ) :
    CEffReg9BA Es L (.op f v r) ((liftAD16 T (sp.preAt v.lg e)).star F) (g.both δ) :=
  proof_op_aux9BA hW1 hLoc hI sp hsp v e (P' := ((liftAD16 T (sp.postAt v.lg e)).star F.wk).and AssnD16.fresh)
    hgen (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

/-! ### The ghost steps -/

/-- observe: the `e` of the part of `P` is learnt.  `P` is functional. -/
theorem CEffReg9BA.observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ}
    {r : CTm9BA T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty →
      ∀ h ∈ (P.subst e).sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp h ⊆ D → Es.Ψ π (I.ty A) D (I.observe A (P.fam γ)) h)
    (hr : CEffReg9BA Es L.wk r (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e)) δ) :
    CEffReg9BA Es L (.observe A P r) ((liftAD16 T (P.subst e)).star F) (g.both δ) :=
  CEffReg9BA.proof_observe hW1 hLoc e hfun hgen hr

end

end Ref

end SSA
