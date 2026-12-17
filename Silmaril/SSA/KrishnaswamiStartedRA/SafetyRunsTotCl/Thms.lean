module

public import Silmaril.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl.Defs
public import Silmaril.SSA.KrishnaswamiStartedSC.Std.TotCl.Thms
public import Silmaril.SSA.KrishnaswamiStartedRA.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl

/-!
# Guarded RA judgements and standard soundness

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/SafetyRunsTotCl.lean` at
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

section

variable {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T}

/-- The two modes give exactly the guarded SC safety clause. -/
theorem raRunsTotClSafety_safeIn_iff (j : CJudg T 𝓔) :
    j.SafeIn (raRunsTotClSafety R hSg) ↔ V933cfb5a.Ref.CJudg.Safe j :=
  Proofs.raRunsTotClSafety_safeIn_iff R hSg j

/-- Interpretation preserves the typing effect and the equality at each flag. -/
theorem CJudg.semIn_raRunsTotCl {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    j.SemIn (raRunsTotClSafety R hSg) E ↔ V933cfb5a.Ref.CJudg.Sem E j :=
  Proofs.CJudg.semIn_raRunsTotCl R hSg

end

end SSA.V933cfb5a.Ref

namespace SSA.V933cfb5a.RAV

open V933cfb5a.SC.Std (poolEqRuns thr specs eff ax)
open Designated.SC.Std (specs_valid)
open SSA.RAV (overT)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard model supplies the guarded laws and determinism. Full uniformity
is required only where the rule set enables it. -/
theorem sound_ra_std {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (Ref.raRunsTotClSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  (Ref.CJudg.semIn_raRunsTotCl (overT 𝔸) specs_valid).2 (V933cfb5a.SC.Std.CDerOn.sound_std hU h)

end SSA.V933cfb5a.RAV
