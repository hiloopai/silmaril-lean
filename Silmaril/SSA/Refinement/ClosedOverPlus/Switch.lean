module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Context.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Adequacy.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOverPlus.Switch

/-!
# Deadlock-sensitive RA equations after the switch to run order

Neel Krishnaswami's reduced table in *ssa-v2*, concurrent refinement §4.14.
The derivations are `SSA.RunOrder.Ref.CDerOn`. The result uses no transport
from the earlier table with the acquire–acquire swap.
-/

public section

namespace SSA.Refinement.ClosedOverPlus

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

/-- (RA-E⁺) An equation with the reduced laws holds in every admissible
program with holes, including the deadlock test. Unrestricted uniformity is
needed only at the outer flag when the equation rules admit it. -/
theorem equation (d : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg b L r r' P)) :
    CtxEq R T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Proofs.equation R h0 hs he @ha hu d

variable {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'}
  {C : CCtx T Γ ξ l Γ' ξ' l' .reg} {P' : CAssn T Γ'} {K : Bool → CRuleD16 → Prop}

/-- For syntactic region contexts of the switched calculus. The context
can use any rules. At any environment and current owned input satisfying
its precondition, both RA starts avoid faults and agree on erased out⁺. -/
theorem plug (d : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg b L r r' P))
    (ct : CCtxDer Sg.lift 𝓔 Ax K L P (.reg L' C P')) (γ : I.env Γ') {h : W} {o : Obs}
    (hp : (((h, emp), o) : LPart A W T.Fml) ∈ P'.sat γ)
    {V : RA.View A} {m : Mem} (hc : R.CurAt V h m) :
    closed R ((C.plug r).den γ) V m = closed R ((C.plug r').den γ) V m ∧
      closed R ((C.plug r).den γ) V m ≠ none :=
  Proofs.plug R h0 hs he @ha hu d ct γ hp hc

end General

section Standard

open SSA.Designated.SC.Std

variable {Δ : Ctx SSA.Std.sigD16} {ζ : Comp Δ} {k : SSA.Std.sigD16.LTy}
  {L₀ : LTyR (thr A).parts Δ k} {t t' : CTm (thr A) Δ ζ k .reg} {P₀ : CAssn (thr A) Δ}

/-- In the standard model every rule may be enabled except unrestricted
uniformity at the outer flag. In particular `det` and `fixUnifN` may be enabled. -/
theorem standard (noUnif : b = true → ¬ Rl true .fixUnif)
    (d : CDerOn (specs A).lift (eff A) (ax A) Rl (.eqReg b L₀ t t' P₀)) :
    CtxEq (SSA.RAV.overT A) (thr A).sem (regTy L₀ P₀) ∅ (regFill t) (regFill t') :=
  equation (SSA.RAV.overT A) not_blocked specs_valid (eff_actValid A)
    (fun h hv hv' => teqAt_ax h hv hv') (fun hb h => (noUnif hb h).elim) d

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
      (model A).Mt.withSched.outPlus left w ≠ none :=
  Proofs.standard_plug_sc noUnif d ct γ hp hj

end Standard

end SSA.Refinement.ClosedOverPlus
