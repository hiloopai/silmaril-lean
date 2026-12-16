module

public import Silmaril.SSA.Krishnaswami.Conc.EffStep.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Step.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EffStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffStep.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
  {Es : EffSem I}

/-- A step whose generator has no predicate. -/
theorem CEffRegRev.none {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ l .reg} :
    CEffRegRev Es L r P (Fx.none.both δ) :=
  fun π hπ => (Fx.not_has_none π (Fx.has_both.1 hπ).1).elim

section

variable (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)

include hW1 hLoc

/-- A step of the model followed by a region.  The step has a triple from `Pre` to `Qs`, and its
tree has `Ψ_π` at the state.  A state of `Qs` at `x`, beside a part of the frame, is a part of `P'`
at `x`, and the region is `π`-safe from the parts of `P'`. -/
theorem eff_stepRev {π : Pred} {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {r : CTm T (A :: Γ) l .reg} {P' : CAssn T (A :: Γ)} {F : CAssn T Γ} (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) (hA : Machine.Acts I.TAct c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : ∀ γ' : I.env (A :: Γ), ∀ q ∈ P'.sat γ', ∀ D : Finset 𝔸, supp γ' ⊆ D →
      supp q.1 ⊆ D → EffAtRev Es π L.wk γ' D (r.den γ') q)
    {h : W} (hh : h ∈ Pre) {D : Finset 𝔸} (hΨ : Es.Ψ π X D c h) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    EffAtRev Es π L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => r.den (γ, j x)) q :=
  proof_eff_stepRev hW1 hLoc γ j hj hc hA hT hQs hlink hr hh hΨ hf hjq hD hqD

theorem CEffRegRev.op (hI : I.mach.NoInvent) {f : S.EOp} (sp : Spec I f) {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v γ)) h)
    (hr : CEffRegRev Es L.wk r ((liftA T (sp.postAt v e)).star F.wk) δ) :
    CEffRegRev Es L (.op f v r) ((liftA T (sp.preAt v e)).star F) (g.both δ) :=
  proof_opEff_auxRev hW1 hLoc hI sp hsp v e hgen (fun _ _ _ hq _ => hq) hr

/-- op for an action whose result is fresh. -/
theorem CEffRegRev.opFresh (hI : I.mach.NoInvent) {f : S.EOp} (sp : Spec I f)
    (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        Es.Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v γ)) h)
    (hr : CEffRegRev Es L.wk r (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh) δ) :
    CEffRegRev Es L (.op f v r) ((liftA T (sp.preAt v e)).star F) (g.both δ) :=
  proof_opEff_auxRev hW1 hLoc hI sp hsp v e (P' := ((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)
    hgen (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

/-! ### The ghost steps -/

/-- exhale: the part of `P` at `e` is given up.  `P` is determinate. -/
theorem CEffRegRev.exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ (P.subst e).sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp h ⊆ D → Es.Ψ π (I.ty A) D (I.exhale A (P.fam γ)) h)
    (hr : CEffRegRev Es L.wk r (F.wk.and (Assn.eqTop e)) δ) :
    CEffRegRev Es L (.exhale A P r) ((liftA T (P.subst e)).star F) (g.both δ) :=
  CEffRegRev.proof_exhale hW1 hLoc e hdet hgen hr

/-- observe: the `e` of the part of `P` is learnt.  `P` is functional. -/
theorem CEffRegRev.observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ (P.subst e).sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp h ⊆ D → Es.Ψ π (I.ty A) D (I.observe A (P.fam γ)) h)
    (hr : CEffRegRev Es L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) δ) :
    CEffRegRev Es L (.observe A P r) ((liftA T (P.subst e)).star F) (g.both δ) :=
  CEffRegRev.proof_observe hW1 hLoc e hfun hgen hr

/-- new: a name that the environment does not have. -/
theorem CEffRegRev.new {P : CAssn T Γ} {r : CTm T (.base I.loc :: Γ) l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ D : Finset 𝔸, Es.Ψ π 𝔸 D I.new emp)
    (hr : CEffRegRev Es L.wk r (P.wk.and Assn.fresh) δ) : CEffRegRev Es L (.new r) P (g.both δ) :=
  CEffRegRev.proof_new hW1 hLoc hgen hr

end

end Ref

end SSA
