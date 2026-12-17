module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.JudgSem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.JudgSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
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

section SafeIn

variable {Sg : Specs I.toInterpretation}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- In the relation of SC the safety clause is `CJudg.SafeByThread`. -/
theorem CJudg.safeIn_sc (j : CJudg T 𝓔) : j.SafeIn (Specified.Ref.scSafety hE hI hW1 hL hSg) ↔ j.SafeByThread :=
  CJudg.proof_safeIn_sc hE hI hW1 hL hSg j

theorem scSafety_toSC : Safety.Moded.ToSC (Specified.Ref.scSafety hE hI hW1 hL hSg) 𝓔 :=
  fun j => (CJudg.safeIn_sc hE hI hW1 hL hSg j).1

end SafeIn

end Ref

end SSA.Vff77e904
