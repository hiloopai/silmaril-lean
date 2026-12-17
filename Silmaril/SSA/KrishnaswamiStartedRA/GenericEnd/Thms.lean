module

public import Silmaril.SSA.KrishnaswamiStartedRA.Closed.Thms
public import Silmaril.SSA.KrishnaswamiStartedRA.Sound.Thms
public import Silmaril.SSA.KrishnaswamiTotalMode.RA.Thms
import Batteries.Tactic.Alias

/-!
# Generic guarded and level-indexed RA end theorems

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/AdequacyRuns.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a.Ref

open Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC Nom SepAlg
open Vff77e904.Ref (CJudg CEffAlg)
open V5f8fd950.Ref (scTotCl)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)

variable {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
  {ε : 𝓔.E []}

/-- The guarded total derivation gives the framed native RA triple.
The observation must be returned. No inhabitant of the formula type is needed. -/
theorem CDerOn.run_tripleTotal_ra (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (SSA.RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  raTotCl_run_tripleTotal_ra R hnb
    (CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h).1 hPre

/-- The earlier premises on laws and determinism, including a nonempty formula type. -/
alias CDerOn.run_tripleTotal_ra_lvl := SSA.TotalMode.Ref.CDerOn.run_tripleTotal_ra

end SSA.V933cfb5a.Ref

namespace SSA.V933cfb5a.RAV

/-- The standard endpoint through the earlier level reading. -/
alias run_tripleTotal_std_lvl := SSA.TotalMode.RAV.run_tripleTotal_std

end SSA.V933cfb5a.RAV
