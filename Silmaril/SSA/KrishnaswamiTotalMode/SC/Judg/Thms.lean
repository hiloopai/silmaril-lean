module

public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Defs
public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.TotalMode.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalMode.SC.Judg

/-!
[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/{JudgSemRuns,SoundRunsOrder,TotClSound}.lean`
at `1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.

The interpretation at a fixed total mode agrees with its corresponding
judgement predicate. Moving from level-indexed to hereditary safety is
an implication. It preserves the effects and the equality at each flag.
-/

public section

namespace SSA.TotalMode.Ref.CJudg

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {𝓔 : TotalMode.Ref.CEffAlg T}
  {Sg : Specs I.toInterpretation}

/-! These equivalences still use the level-indexed total relation. -/

export SSA.Vff77e904.Ref.CJudg (safeIn_scRuns semIn_scRuns)
export SSA.V8360033b.Ref.CJudg (safeT_scTot validT_scTot)

/-- Safety by a thread implies the level-indexed reading on runs. -/
theorem SafeByThread.safeLvl {j : TotalMode.Ref.CJudg T 𝓔} (h : j.SafeByThread) : SafeLvl j :=
  Vff77e904.Ref.CJudg.SafeByThread.safe h

/-- The previous interpretation implies level-indexed validity. -/
theorem SemLvl.valid {E : Bool → EqSemRuns T} {j : TotalMode.Ref.CJudg T 𝓔}
    (h : SemLvl E j) : ValidLvl j :=
  Vff77e904.Ref.CJudg.Sem.valid h

/-- This conversion needs the full, level-indexed transfer to runs. -/
theorem SemIn.validLvl {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : TotalMode.Ref.CJudg T 𝓔} (h : j.SemIn 𝒮 E)
    (hS : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔) : ValidLvl j :=
  Vff77e904.Ref.CJudg.SemIn.valid h hS

/-- Select the hereditary relation at total typings. -/
theorem safeT_scTotCl (j : TotalMode.Ref.CJudg T 𝓔) : SafeT (scTotCl T) j ↔ Safe j :=
  Proofs.safeT_scTotCl j

/-- The effect clause is shared at both readings of the total mode. -/
theorem validT_scTotCl (j : TotalMode.Ref.CJudg T 𝓔) : ValidT (scTotCl T) j ↔ Valid j :=
  and_congr_left' (safeT_scTotCl j)

/-- An equality on runs ensures validity of both sides. -/
theorem Sem.valid {E : Bool → EqSemRuns T} {j : TotalMode.Ref.CJudg T 𝓔}
    (h : Sem E j) : Valid j :=
  Proofs.sem_valid h

/-- An original total triple belongs to its hereditary lower closure. -/
theorem SafeLvl.safe {j : TotalMode.Ref.CJudg T 𝓔} (h : SafeLvl j) : Safe j :=
  Proofs.safeLvl_safe h

/-- Change the total clause and keep the effect. -/
theorem ValidLvl.valid {j : TotalMode.Ref.CJudg T 𝓔} (h : ValidLvl j) : Valid j :=
  ⟨SafeLvl.safe h.1, h.2⟩

/-- Change the total clause and keep the same interpretation of equations. -/
theorem SemLvl.sem {E : Bool → EqSemRuns T} {j : TotalMode.Ref.CJudg T 𝓔}
    (h : SemLvl E j) : Sem E j :=
  Proofs.semLvl_sem h

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- The moded SC relation combining runs and hereditary totals gives the default safety clause. -/
theorem safeIn_scRunsTotCl (j : TotalMode.Ref.CJudg T 𝓔) :
    j.SafeIn (scRunsTotClSafety hE hI hW1 hL hSg) ↔ Safe j :=
  Proofs.safeIn_scRunsTotCl hE hI hW1 hL hSg j

/-- The same choice of modes gives the default interpretation of every judgement. -/
theorem semIn_scRunsTotCl {E : Bool → EqSemRuns T} {j : TotalMode.Ref.CJudg T 𝓔} :
    j.SemIn (scRunsTotClSafety hE hI hW1 hL hSg) E ↔ Sem E j :=
  Proofs.semIn_scRunsTotCl hE hI hW1 hL hSg

end SSA.TotalMode.Ref.CJudg
