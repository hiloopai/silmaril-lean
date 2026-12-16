module

public import Silmaril.SSA.Krishnaswami.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.Step

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Step.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

section

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- A step of the model followed by a region.  The step has a triple from `Pre` to `Qs`.  A state
of `Qs` at `x`, beside a part of the frame, is a part of `P'` at `x`. -/
theorem safe_stepRev {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X} {r : CTm T (A :: Γ) l .reg}
    {P' : CAssn T (A :: Γ)} {F : CAssn T Γ} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) (hA : Machine.Acts I.TAct c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : CValidRegRev L.wk r P') {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    SafeAtRev L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => r.den (γ, j x)) q :=
  proof_safe_stepRev hE hW1 γ j hj hc hA hT hQs hlink hr hh hf hjq hD hqD

theorem CValidRegRev.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegRev L.wk r ((liftA T (sp.postAt v e)).star F.wk)) :
    CValidRegRev L (.op f v r) ((liftA T (sp.preAt v e)).star F) :=
  proof_op_auxRev hE hW1 hI hL sp hsp v e (fun _ _ _ hq _ => hq) hr

/-- op for an action whose result is fresh.  alloc-fresh is the instance at `alloc`. -/
theorem CValidRegRev.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegRev L.wk r (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)) :
    CValidRegRev L (.op f v r) ((liftA T (sp.preAt v e)).star F) :=
  proof_op_auxRev hE hW1 hI hL sp hsp v e (P' := ((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)
    (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

/-! ### The ghost steps -/

/-- inhale: a part of `P` at some `x` arrives. -/
theorem CValidRegRev.inhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (hr : CValidRegRev L.wk r ((liftA T P).star F.wk)) :
    CValidRegRev L (.inhale A P r) F :=
  CValidRegRev.proof_inhale hE hW1 hr

/-- exhale: the part of `P` at `e` is given up.  `P` is determinate. -/
theorem CValidRegRev.exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : CValidRegRev L.wk r (F.wk.and (Assn.eqTop e))) :
    CValidRegRev L (.exhale A P r) ((liftA T (P.subst e)).star F) :=
  CValidRegRev.proof_exhale hE hW1 e hdet hr

/-- observe: the `e` of the part of `P` is learnt.  `P` is functional. -/
theorem CValidRegRev.observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : CValidRegRev L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    CValidRegRev L (.observe A P r) ((liftA T (P.subst e)).star F) :=
  CValidRegRev.proof_observe hE hW1 e hfun hr

/-- new: a name that the environment does not have. -/
theorem CValidRegRev.new {P : CAssn T Γ} {r : CTm T (.base I.loc :: Γ) l .reg}
    (hr : CValidRegRev L.wk r (P.wk.and Assn.fresh)) : CValidRegRev L (.new r) P :=
  CValidRegRev.proof_new hE hW1 hr

end

end Ref

end SSA
