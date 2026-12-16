module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.StepTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/StepTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

section

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- A step of the model followed by a region, in the total mode.  The step is one node, with a
total triple from `Pre` to `Qs`.  A state of `Qs` at `x`, beside a part of the frame, is a part of
`P'` at `x`. -/
theorem safe_stepTD16 {A : S.Ty} {a : I.sig.Act} {r : CTmD16 T (A :: Γ) l .reg}
    {P' : CAssnD16 T (A :: Γ)} {F : CAssnD16 T Γ} (γ : I.env Γ) (j : I.sig.R a → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.op a : I.T (I.sig.R a)))
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach)
      (Tree.op a : I.T (I.sig.R a)))
    {Pre : Set W} {Qs : Set (I.sig.R a × W)} (hT : I.M.TripleTotal (Tree.op a) Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPartD16 T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : CValidRegTD16 L.wk r P') {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPartD16 T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {m : WithTop ℕ} {O : Finset ℕ} (ha : q.2.Allows m O) :
    SafeAtTD16 L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op a : I.T (I.sig.R a)))
        fun x => r.den (γ, j x)) q m O :=
  proof_safe_stepTD16 hE hW1 γ j hj hc hA hT hQs hlink hr hh hf hjq hD hqD ha

theorem CValidRegTD16.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r : CTmD16 T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegTD16 L.wk r ((liftAD16 T (sp.postAt v e)).star F.wk)) :
    CValidRegTD16 L (.op f v r) ((liftAD16 T (sp.preAt v e)).star F) :=
  proof_opAuxStepTotD16 hE hW1 hI hL sp hsp v e (fun _ _ _ hq _ => hq) hr

/-- op for an action whose result is fresh.  alloc-fresh is the instance at `alloc`. -/
theorem CValidRegTD16.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r : CTmD16 T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegTD16 L.wk r (((liftAD16 T (sp.postAt v e)).star F.wk).and AssnD16.fresh)) :
    CValidRegTD16 L (.op f v r) ((liftAD16 T (sp.preAt v e)).star F) :=
  proof_opAuxStepTotD16 hE hW1 hI hL sp hsp v e (P' := ((liftAD16 T (sp.postAt v e)).star F.wk).and AssnD16.fresh)
    (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

/-! ### The ghost steps -/

/-- observe: the `e` of the part of `P` is learnt.  `P` is functional. -/
theorem CValidRegTD16.observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ}
    {r : CTmD16 T (A :: Γ) l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hr : CValidRegTD16 L.wk r (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) :
    CValidRegTD16 L (.observe A P r) ((liftAD16 T (P.subst e)).star F) :=
  CValidRegTD16.proof_observe hE hW1 e hfun hr

end

end Ref

end SSA
