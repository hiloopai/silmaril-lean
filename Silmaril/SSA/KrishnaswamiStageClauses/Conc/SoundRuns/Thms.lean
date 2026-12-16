module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SoundRuns.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.Conc.SoundRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRuns.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Lockset

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- **Soundness for validity on runs**: a judgement derivable with the rules `R` has its meaning in
the moded relation with validity on runs at the partial mode.  A typing of the partial mode is
valid on runs, one of the total mode is valid as today, and each has the predicates of its effect.
The hypotheses are those of `CDerOn.soundIn`, but for `ro-inv`, whose safety clause validity on
runs has: where `R false` has a rule `eq-effect`, what is valid on runs is valid in SC. -/
theorem CDerOn.soundRunsWithRo (E : Bool → EqSem T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab →
      (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).ToSC 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    Specified.Ref.CJudg.SemIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E Es j :=
  CDerOn.proof_soundRunsWithRo E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN hSC h

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
  {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
  (hR' : ¬ R false .eqEffectLab)

include hE hI hW1 hL hSg hG hR hR'

/-- Soundness for validity on runs, for a set of rules without `eq-effect`, with no hypothesis on
equality: the equality is "both sides are safe". -/
theorem CDerOn.semIn_runs_with_roInv {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    Specified.Ref.CJudg.SemIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) (fun _ => EqSem.ofSafe T hE hW1) Es j :=
  CDerOn.proof_semIn_runs_with_roInv hE hI hW1 hL hSg hG hR hR' h

/-- **A typed region is valid on runs.**  A typing of a region derivable without `eq-effect`, in
either mode, is valid in the relation of validity on runs: from each part of its
precondition, knowing the names of the environment and of the part, its tree is valid on runs for
the postcondition of its stoup type (`scRuns_validReg`).  In the partial mode each rule is sound
by the law or the clause of validity on runs; in the total mode it is the typing of today, and
then total safety gives validity on runs. -/
theorem CDerOn.reg_validRuns_with_roInv {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : (scRuns T).ValidReg L r P :=
  CDerOn.proof_reg_validRuns_with_roInv hE hI hW1 hL hSg hG hR hR' h

/-- **A typed label term is valid on runs**, at each exit. -/
theorem CDerOn.lab_validRuns_with_roInv {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : (scRuns T).ValidLab L t M :=
  CDerOn.proof_lab_validRuns_with_roInv hE hI hW1 hL hSg hG hR hR' h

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
  CDerOn.proof_reg_validRuns_of_noRoInv hE hI hW1 hL hSg hRo hR hR' h

/-- The same for a label term, at each exit. -/
theorem CDerOn.lab_validRuns_of_noRoInv {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : (scRuns T).ValidLab L t M :=
  CDerOn.proof_lab_validRuns_of_noRoInv hE hI hW1 hL hSg hRo hR hR' h

end SafetyHalf

end Ref

end SSA.Lockset
