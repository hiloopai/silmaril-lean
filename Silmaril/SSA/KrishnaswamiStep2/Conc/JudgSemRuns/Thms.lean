module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.JudgSemRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.JudgSemRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSemRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- (S) gives (R): a judgement with the safety clause of SC has the safety clause on runs. -/
theorem CJudg.SafeByThread.safe {j : CJudg T 𝓔} (h : j.SafeByThread) : j.Safe :=
  CJudg.SafeByThread.proof_safe h

theorem CJudg.ValidSeg.validRunsSeg {Es : EffSem I} {j : CJudg T 𝓔} (h : j.ValidSeg Es) :
    j.ValidRunsSeg Es :=
  ⟨h.1.safe, h.2⟩

section SafeIn

variable {Sg : Specs I.toInterpretation}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- In the moded relation with validity on runs at the partial mode the safety clause is
`CJudg.Safe`. -/
theorem CJudg.safeIn_scRuns (j : CJudg T 𝓔) :
    j.SafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) ↔ j.Safe :=
  CJudg.proof_safeIn_scRuns hE hI hW1 hL hSg j

end SafeIn

end Ref

end SSA.Vff77e904
