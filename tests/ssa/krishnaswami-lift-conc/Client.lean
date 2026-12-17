module

import Silmaril.SSA.KrishnaswamiLift.SC.Conc.Thms

/-!
Silmaril examples of Neel Krishnaswami's concurrent calculus at
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. The context has a typed
label on the left of an `slet` and a region hole on the right.
-/

namespace SSA.V2cf150ea.Client

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Sg : Specs I.toInterpretation} {𝓔 : Ref.CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {r r' : CTm T Γ ξ l .reg}

def stoupOnly (_ : Bool) (c : CRuleD16) : Prop := c = .stoup

theorem sideTyping (μ : Mode) :
    Ref.CDerOn Sg.lift 𝓔 Ax stoupOnly (.lab μ L (.stoup (ξ := ξ)) L) :=
  .stoup rfl μ

theorem typedTest :
    Ref.CCtxDer Sg.lift 𝓔 Ax stoupOnly L P
      (.reg L (.sletR .stoup (.hole (ξ' := ξ))) P) :=
  .sletRegR (sideTyping .part) .hole

theorem sameTests :
    SC.CtxEqAt Sg 𝓔 Ax stoupOnly L P r r' ↔
      Vff77e904.SC.CtxEqAt Sg 𝓔 Ax stoupOnly L P r r' :=
  SC.CtxEqAt.iff_previous (fun h => nomatch h)

theorem outcomes (h : Vff77e904.SC.CtxEqAt Sg 𝓔 Ax stoupOnly L P r r')
    (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((CTm.slet .stoup r).den γ)))) w =
      I.Mt.withSched.out (run (St.init (Tree.forget ((CTm.slet .stoup r').den γ)))) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((CTm.slet .stoup r).den γ)))) w ∧
    ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((CTm.slet .stoup r').den γ)))) w :=
  SC.CtxEqAt.ofPrevious h typedTest γ hp hj

theorem validSide (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (𝓔 : Ref.CEffAlg T) (Ax : CAx T) :
    (scRuns T).ValidLab L (.stoup (ξ := ξ)) L :=
  Ref.CDerOn.lab_validRuns_of_noRoInv hE hI hW1 hL hSg (R := stoupOnly)
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
    (sideTyping (𝓔 := 𝓔) (Ax := Ax) .part)

/-- Remove a ghost observation in front of an embedded computational body.
The effect of the new partial typing retains all promises of the input effect. -/
theorem discardObservation {A : S.Ty} (Q : Assn I.toInterpretation (A :: Γ))
    (u : LTm S ξ.ctx l .reg) {ε : 𝓔.E Γ}
    (h : Ref.CDerOn Sg.lift 𝓔 Ax (fun _ => CRuleD16.NoRoInv)
      (.reg .part L (.observe A Q (Designated.LTm.embAt T ξ.g u)) P ε)) :
    Ref.CDer Sg.lift 𝓔 Ax (.eqReg false L (.observe A Q (Designated.LTm.embAt T ξ.g u))
      (Designated.LTm.embAt T ξ u) P) ∧
    ∃ ε' : 𝓔.E Γ, Ref.CDerOn Sg.lift 𝓔 Ax (fun _ => CRuleD16.NoRoInv)
      (.reg .part L (Designated.LTm.embAt T ξ u) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  Ref.CDerOn.erase_reg CRuleD16.noRoInv_of_isGen CRuleD16.not_noRoInv
    (fun e => e.2.1 rfl) (fun e => e.2.2 rfl) CRuleD16.hasPart_noRoInv h (Mode.Below.refl _)
    (CTm.erase_embAt (ξ := ξ.g (A := A)) u)

end SSA.V2cf150ea.Client
