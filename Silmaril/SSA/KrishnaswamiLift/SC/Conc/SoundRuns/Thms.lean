module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundRuns.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/SoundRuns.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

His statements use the partial read-only rule. Silmaril obtains them
from his preceding results by inclusion of the revised derivations.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Interpret partial typings by validity on runs and total typings by total safety.
The premises about effects and equality reflect the enabled rules. -/
theorem CDerOn.soundRuns (E : Bool → EqSem T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab →
      Vff77e904.Ref.Safety.Moded.ToSC (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemInSeg (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E Es :=
  Vff77e904.Ref.CDerOn.soundRuns E hE hI hW1 hL hSg hG hA1 hLaw hK hDet hU hUN hSC h.toPrevious

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
  {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
  (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)

include hE hI hW1 hL hSg hG hA1 hR hR'

/-- Soundness for validity on runs, for a set of rules without `eq-effect`, with no hypothesis on
equality: the equality is "both sides are safe". -/
theorem CDerOn.semIn_runs {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemInSeg (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) (fun _ => EqSem.ofSafe T hE hW1) Es :=
  Vff77e904.Ref.CDerOn.semIn_runs hE hI hW1 hL hSg hG hA1 hR hR' h.toPrevious

/-- A region typed in either mode without the inner equation-to-effect rules is valid on runs. -/
theorem CDerOn.reg_validRuns {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : (scRuns T).ValidReg L r P :=
  Vff77e904.Ref.CDerOn.reg_validRuns hE hI hW1 hL hSg hG hA1 hR hR' h.toPrevious

/-- **A typed label term is valid on runs**, at each exit. -/
theorem CDerOn.lab_validRuns {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : (scRuns T).ValidLab L t M :=
  Vff77e904.Ref.CDerOn.lab_validRuns hE hI hW1 hL hSg hG hA1 hR hR' h.toPrevious

end Corollaries

section SafetyHalf

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {R : Bool → CRuleD16 → Prop} (hRo : ¬ R false .roInv) (hR : ¬ R false .eqEffectReg)
  (hR' : ¬ R false .eqEffectLab)

include hE hI hW1 hL hSg hRo hR hR'

/-- **A typed region is valid on runs, by the safety half alone.**  For a set of rules without
`ro-inv` and `eq-effect` it is `CDerOn.reg_validIn` at the moded relation with validity on runs:
no effect semantics, and nothing asked of the generators. -/
theorem CDerOn.reg_validRuns_of_noRoInv {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : (scRuns T).ValidReg L r P :=
  Vff77e904.Ref.CDerOn.reg_validRuns_of_noRoInv hE hI hW1 hL hSg hRo hR hR' h.toPrevious

/-- The same for a label term, at each exit. -/
theorem CDerOn.lab_validRuns_of_noRoInv {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : (scRuns T).ValidLab L t M :=
  Vff77e904.Ref.CDerOn.lab_validRuns_of_noRoInv hE hI hW1 hL hSg hRo hR hR' h.toPrevious

end SafetyHalf

end Ref

end SSA.V2cf150ea
