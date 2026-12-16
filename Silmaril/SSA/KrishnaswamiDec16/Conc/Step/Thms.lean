module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Step.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Step

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Step.lean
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

/-- A step of the model followed by a region.  The step has a triple from `Pre` to `Qs`.  A state
of `Qs` at `x`, beside a part of the frame, is a part of `P'` at `x`. -/
theorem safe_stepD16 {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X} {r : CTmD16 T (A :: Γ) l .reg}
    {P' : CAssnD16 T (A :: Γ)} {F : CAssnD16 T Γ} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c)
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPartD16 T h) f qf → qf ∈ P'.sat (γ, j x))
    (hr : CValidRegD16 L.wk r P') {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPartD16 T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    SafeAtD16 L γ D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => r.den (γ, j x)) q :=
  proof_safe_stepD16 hE hW1 γ j hj hc hA hT hQs hlink hr hh hf hjq hD hqD

theorem CValidRegD16.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r : CTmD16 T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegD16 L.wk r ((liftAD16 T (sp.postAt v e)).star F.wk)) :
    CValidRegD16 L (.op f v r) ((liftAD16 T (sp.preAt v e)).star F) :=
  proof_opAuxStepD16 hE hW1 hI hL sp hsp v e (fun _ _ _ hq _ => hq) hr

/-- op for an action whose result is fresh.  alloc-fresh is the instance at `alloc`. -/
theorem CValidRegD16.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r : CTmD16 T (S.etrg f :: Γ) l .reg}
    (hr : CValidRegD16 L.wk r (((liftAD16 T (sp.postAt v e)).star F.wk).and AssnD16.fresh)) :
    CValidRegD16 L (.op f v r) ((liftAD16 T (sp.preAt v e)).star F) :=
  proof_opAuxStepD16 hE hW1 hI hL sp hsp v e (P' := ((liftAD16 T (sp.postAt v e)).star F.wk).and AssnD16.fresh)
    (fun _ _ _ hq hfr => ⟨hq, hfr trivial⟩) hr

/-! ### The ghost steps -/

/-- observe: the `e` of the part of `P` is learnt.  `P` is functional. -/
theorem CValidRegD16.observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ}
    {r : CTmD16 T (A :: Γ) l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hr : CValidRegD16 L.wk r (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) :
    CValidRegD16 L (.observe A P r) ((liftAD16 T (P.subst e)).star F) :=
  CValidRegD16.proof_observe hE hW1 e hfun hr

end

end Ref

end SSA
