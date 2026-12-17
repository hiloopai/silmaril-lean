module

public import Silmaril.SSA.KrishnaswamiLift.Generic.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseLayers.Defs

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EraseLayers.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

The author tests equality in every typed context. Its side derivations
use the partial read-only rule. Silmaril adds the two comparisons below.
-/

@[expose] public section

namespace SSA.V2cf150ea.SC

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- In every admitted region context, both plugs have the same scheduler outcomes
on precondition states with a compatible frame, and neither faults. -/
def CtxEqAt (Sg : Specs I.toInterpretation) (𝓔 : Vff77e904.Ref.CEffAlg T) (Ax : CAx T)
    (R : Bool → CRuleD16 → Prop)
    (L' : LTyR T.parts Γ' l') (P' : CAssn T Γ') (r r' : CTm T Γ' ξ' l' .reg) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg}, Ref.CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P) → ∀ (γ : I.env Γ)
    {h₀ g w : W} {o : Obs}, (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ → Join h₀ g w →
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
      I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w

variable {Sg : Specs I.toInterpretation} {𝓔 : Vff77e904.Ref.CEffAlg T} {Ax : CAx T}
  {R : Bool → CRuleD16 → Prop} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {r r' : CTm T Γ' ξ' l' .reg}

/-- Every revised context is a test admitted by the preceding calculus. -/
theorem CtxEqAt.ofPrevious (h : Vff77e904.SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') :
    CtxEqAt Sg 𝓔 Ax R L' P' r r' :=
  fun hC => h hC.toPrevious

/-- With read-only framing disabled on typings the two sets of tests coincide. -/
theorem CtxEqAt.iff_previous (off : ¬ R false .roInv) :
    CtxEqAt Sg 𝓔 Ax R L' P' r r' ↔ Vff77e904.SC.CtxEqAt Sg 𝓔 Ax R L' P' r r' :=
  ⟨fun h {_ _ _ _ _ _} hC => h (Ref.CCtxDer.ofPrevious off hC), CtxEqAt.ofPrevious⟩

end SSA.V2cf150ea.SC
