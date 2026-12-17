module

public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolLocalEnds.Thms
public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.TotClSound.Thms
public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedSC.Conc.Judg
import Silmaril.Proofs.SSA.KrishnaswamiStartedSC.Conc.Pool

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded SC guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).

Joint soundness still tests laws, effect transfer and both uniformity
rules at the flags where they are enabled.
-/

public section

namespace SSA.V933cfb5a.Ref.CJudg

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {𝓔 : V933cfb5a.Ref.CEffAlg T}
  {Sg : Specs I.toInterpretation}

/-- Select the hereditary relation at total typings. -/
theorem safeT_scTotCl (j : V933cfb5a.Ref.CJudg T 𝓔) : SafeT (scTotCl T) j ↔ Safe j :=
  Proofs.safeT_scTotCl j

/-- The effect clause is shared at both readings of the total mode. -/
theorem validT_scTotCl (j : V933cfb5a.Ref.CJudg T 𝓔) : ValidT (scTotCl T) j ↔ Valid j :=
  and_congr_left' (safeT_scTotCl j)

/-- An equality on runs ensures validity of both sides. -/
theorem Sem.valid {E : Bool → EqSemRuns T} {j : V933cfb5a.Ref.CJudg T 𝓔}
    (h : Sem E j) : Valid j :=
  Proofs.sem_valid h

/-- An original total triple belongs to its hereditary lower closure. -/
theorem SafeLvl.safe {j : V933cfb5a.Ref.CJudg T 𝓔} (h : SafeLvl j) : Safe j :=
  Proofs.safeLvl_safe h

/-- Change the total clause and keep the effect. -/
theorem ValidLvl.valid {j : V933cfb5a.Ref.CJudg T 𝓔} (h : ValidLvl j) : Valid j :=
  ⟨SafeLvl.safe h.1, h.2⟩

/-- Change the total clause and keep the same interpretation of equations. -/
theorem SemLvl.sem {E : Bool → EqSemRuns T} {j : V933cfb5a.Ref.CJudg T 𝓔}
    (h : SemLvl E j) : Sem E j :=
  Proofs.semLvl_sem h

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- The moded SC relation combining runs and hereditary totals gives the default safety clause. -/
theorem safeIn_scRunsTotCl (j : V933cfb5a.Ref.CJudg T 𝓔) :
    j.SafeIn (scRunsTotClSafety hE hI hW1 hL hSg) ↔ Safe j :=
  Proofs.safeIn_scRunsTotCl hE hI hW1 hL hSg j

/-- The same choice of modes gives the default interpretation of every judgement. -/
theorem semIn_scRunsTotCl {E : Bool → EqSemRuns T} {j : V933cfb5a.Ref.CJudg T 𝓔} :
    j.SemIn (scRunsTotClSafety hE hI hW1 hL hSg) E ↔ Sem E j :=
  Proofs.semIn_scRunsTotCl hE hI hW1 hL hSg

end SSA.V933cfb5a.Ref.CJudg

namespace SSA.V933cfb5a

open Designated
open Designated.Ref hiding CJudg CEffAlg CLaw
open Designated.SC
open Vff77e904.Ref (PoolThreadLawsRuns PoolRoLawsOrder)
open SSA.Ref (CRuleD16 PoolInnerLawsRuns PoolRoLawsTrees)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open Vaa55df56.Ref (PoolTotLaws satOrderIn_ofPool)
open Vf103e7f4.Ref (CTotEndsS poolLawRuns_forkFirst_endsS poolLawRuns_forkPast_endsS)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- The partial typing premises and both sides of equations are valid on runs. -/
theorem scRunsTotClSafety_toRunsPart (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    V8360033b.Ref.Safety.Moded.ToRunsPart (scRunsTotClSafety hE hI hW1 hL hSg) 𝓔 :=
  Proofs.Ref.scRunsTotClSafety_toRunsPart hE hI hW1 hL hSg

/-- Instantiate the joint induction with hereditary total validity, order effects and
the selected equations on runs. Each rule obligation is indexed by its enabling flag. -/
theorem CDerOn.soundIn_totCl (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemIn (scRunsTotClSafety hE hI hW1 hL hSg) E :=
  V8360033b.Ref.CDerOn.soundIn (scRunsTotClSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg h𝓔 hnb
    hLaw hLe hDet hU hUN (fun _ _ => V4b3f8f5b.Ref.scRuns_roInvAtR hW1)
    (scRunsTotClSafety_toRunsPart hE hI hW1 hL hSg) h

/-- Pool equality satisfies the determinism rule with hereditary total validity.
Nondivergence at fitting starts suffices for the reverse order. -/
theorem _root_.SSA.V933cfb5a.SC.EqSemRuns.pool_detSoundOrderIn_totCl
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    DetSoundOrderIn (EqSemRuns.pool T hE hI hW1 hL) (scTotCl T) :=
  Proofs.SC.EqSemRuns.pool_detSoundOrderIn_totCl hE hI hW1 hL hnb

/-- A hereditarily valid local region supplies the triple required at parts with a start. -/
theorem scTotCl_local_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {d : CTm T Γ ξ l .reg}
    {F : CAssn T Γ} (hd : d.Local) (h : (scTotCl T).ValidReg L d F) : CTotEndsS d F :=
  Proofs.Ref.scTotCl_local_endsS hE hI hW1 hL hnb hd h

/-- Derive discard using the read-only tree law and both fork laws using fitting starts. -/
theorem poolTotLaws_totCl (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hRo : PoolRoLawsTrees T) :
    PoolTotLaws T 𝓔 (scTotCl T) :=
  Proofs.Ref.poolTotLaws_totCl hE hI hW1 hL hnb hRo

/-- Pool equality satisfies the laws with hereditary total premises at either flag. -/
theorem satOrderIn_totCl_ofPool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hThr : PoolThreadLawsRuns T 𝓔)
    (hRoO : PoolRoLawsOrder T 𝓔) (hRo : PoolRoLawsTrees T) (hIn : PoolInnerLawsRuns T Ax)
    (b : Bool) :
    SatOrderIn (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (scTotCl T) b :=
  satOrderIn_ofPool hE hI hW1 hL hThr hRoO (poolTotLaws_totCl hE hI hW1 hL hnb hRo) hIn b

namespace CDerOn

export SSA.TotalMode.Ref.CDerOn (sound_lvl sem_pool_lvl regT_valid_lvl)

/-- Hereditary joint soundness. The effect rules require order inclusion at
their premise flag. The two uniformity rules have separate obligations. -/
theorem sound (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : CJudg.Sem E j :=
  (CJudg.semIn_scRunsTotCl hE hI hW1 hL hSg).1
    (soundIn_totCl E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h)

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → SatOrderIn (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (scTotCl T) b)
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)

include hSg h𝓔 hnb hLaw hU

/-- Pool equality supplies order inclusion, hereditary determinism and the restricted uniformity rule. -/
theorem sem_pool {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    CJudg.Sem (fun _ => EqSemRuns.pool T hE hI hW1 hL) j :=
  sound _ hE hI hW1 hL hSg h𝓔 hnb hLaw (fun _ _ => EqSemRuns.pool_inOrder hE hI hW1 hL)
    (fun _ _ => V933cfb5a.SC.EqSemRuns.pool_detSoundOrderIn_totCl hE hI hW1 hL hnb) hU
    (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) h

/-- A total region has hereditary validity and the stated predicates on the order on runs. -/
theorem regT_valid {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot L r P ε)) :
    (scTotCl T).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h

end CDerOn
end Ref
end SSA.V933cfb5a
