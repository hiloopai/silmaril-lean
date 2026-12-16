module

public import Silmaril.SSA.Krishnaswami.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.StepTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/StepTot.lean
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

/-- A step of the model followed by a region, in the total mode.  The step is one node, with a
total triple from `Pre` to `Qs`.  A state of `Qs` at `x`, beside a part of the frame, is a part of
`P'` at `x`. -/
theorem safe_stepTRev {A : S.Ty} {a : I.sig.Act} {r : CTm T (A :: Γ) l .reg}
    {P' : CAssn T (A :: Γ)} {F : CAssn T Γ} (γ : I.env Γ) (j : I.sig.R a → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.op a : I.T (I.sig.R a)))
    (hA : Machine.Acts I.TAct (Tree.op a : I.T (I.sig.R a)))
    {Pre : Set W} {Qs : Set (I.sig.R a × W)} (hT : I.M.TripleTotal (Tree.op a) Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : CValidRegTRev L.wk r P') {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {m : WithTop ℕ} {O : Finset ℕ} (ha : q.2.Allows m O) :
    SafeAtTRev L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op a : I.T (I.sig.R a)))
        fun x => r.den (γ, j x)) q m O :=
  proof_safe_stepTRev hE hW1 γ j hj hc hA hT hQs hlink hr hh hf hjq hD hqD ha

theorem CValidRegTRev.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegTRev L.wk r ((liftA T (sp.postAt v e)).star F.wk)) :
    CValidRegTRev L (.op f v r) ((liftA T (sp.preAt v e)).star F) :=
  proof_opTot_auxRev hE hW1 hI hL sp hsp v e (fun _ _ _ hq _ => hq) hr

/-- op for an action whose result is fresh.  alloc-fresh is the instance at `alloc`. -/
theorem CValidRegTRev.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegTRev L.wk r (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)) :
    CValidRegTRev L (.op f v r) ((liftA T (sp.preAt v e)).star F) :=
  proof_opTot_auxRev hE hW1 hI hL sp hsp v e (P' := ((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)
    (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

/-! ### The ghost steps -/

/-- inhale↓: a part of `P` at some `x` arrives.  `P` is available: beside every state there is room
for a part of it.  The states have (W2). -/
theorem CValidRegTRev.inhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)}
    {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} (hav : P.Avail)
    (hr : CValidRegTRev L.wk r ((liftA T P).star F.wk)) :
    CValidRegTRev L (.inhale A P r) F :=
  CValidRegTRev.proof_inhale hE hW1 hW2 hav hr

/-- exhale: the part of `P` at `e` is given up.  `P` is determinate. -/
theorem CValidRegTRev.exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : CValidRegTRev L.wk r (F.wk.and (Assn.eqTop e))) :
    CValidRegTRev L (.exhale A P r) ((liftA T (P.subst e)).star F) :=
  CValidRegTRev.proof_exhale hE hW1 e hdet hr

/-- observe: the `e` of the part of `P` is learnt.  `P` is functional. -/
theorem CValidRegTRev.observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : CValidRegTRev L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    CValidRegTRev L (.observe A P r) ((liftA T (P.subst e)).star F) :=
  CValidRegTRev.proof_observe hE hW1 e hfun hr

/-- new: a name that the environment does not have. -/
theorem CValidRegTRev.new {P : CAssn T Γ} {r : CTm T (.base I.loc :: Γ) l .reg}
    (hr : CValidRegTRev L.wk r (P.wk.and Assn.fresh)) : CValidRegTRev L (.new r) P :=
  CValidRegTRev.proof_new hE hW1 hr

end

end Ref

end SSA
