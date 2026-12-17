module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.JudgSemRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiJudgRuns.Conc.JudgSemRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSemRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- (S) gives (R): a judgement with the safety clause of SC has the safety clause on runs. -/
theorem _root_.SSA.Ref.CJudg.Safe.safeRuns {j : CJudg T 𝓔} (h : j.Safe) : j.SafeRuns :=
  JudgRunsProofs.CJudg.Safe.safeRuns h

/-- Carry the same effect clause from SC validity to run validity. -/
theorem _root_.SSA.Ref.CJudg.Valid.validRuns {Es : EffSem I} {j : CJudg T 𝓔} (h : j.Valid Es) :
    j.ValidRuns Es :=
  ⟨_root_.SSA.Ref.CJudg.Safe.safeRuns h.1, h.2⟩

section SafeIn

variable {Sg : Specs I.toInterpretation}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- In the moded relation with validity on runs at the partial mode the safety clause is
`CJudg.SafeRuns`. -/
theorem _root_.SSA.Ref.CJudg.safeIn_scRuns (j : CJudg T 𝓔) :
    SSA.Specified.Ref.CJudg.SafeIn (SSA.Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j ↔ j.SafeRuns :=
  JudgRunsProofs.CJudg.safeIn_scRuns hE hI hW1 hL hSg j

end SafeIn

end SSA.Designated.Ref

namespace SSA.Designated.Ref.CJudg.Safe
export _root_.SSA.Ref.CJudg.Safe (safeRuns)
end SSA.Designated.Ref.CJudg.Safe

namespace SSA.Ref.CJudg.Valid
end SSA.Ref.CJudg.Valid

namespace SSA.Designated.Ref.CJudg.Valid
export _root_.SSA.Ref.CJudg.Valid (validRuns)
end SSA.Designated.Ref.CJudg.Valid

namespace SSA.Designated.Ref.CJudg
export _root_.SSA.Ref.CJudg (safeIn_scRuns)
end SSA.Designated.Ref.CJudg
