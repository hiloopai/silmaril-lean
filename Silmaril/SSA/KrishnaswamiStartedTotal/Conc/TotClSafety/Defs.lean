module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClLaws.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotClSafety.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

@[expose] public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

section

variable {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- Total safety with hereditary continuation and order clauses. -/
def scTotClSafety : Specified.Ref.Safety T Sg.lift .tot where
  toSafeRel := scTotCl T
  knMono := scTotCl_knMono
  ret := scTotCl_ret
  cons := scTotCl_cons
  seq := scTotCl_seq hE hI hW1 hL
  frame := scTotCl_frame hW1
  forget := scTotCl_forget_names hE hW1
  loop h := nomatch h
  loopT _ := scTotCl_loopT hE hI hW1 hL
  op := scTotCl_op hE hI hW1 hL hSg
  observe := scTotCl_observe hE hI hW1 hL
  fork h := nomatch h
  forkT _ := scTotCl_fork hE hI hW1 hL
  join h := nomatch h
  joinT _ := scTotCl_join hE hI hW1 hL
  detach := scTotCl_detach hE hI hW1 hL
  newlock := scTotCl_newlock hE hI hW1 hL rfl
  acquire := scTotCl_acquire hE hI hW1 hL rfl
  release := scTotCl_release hE hI hW1 hL rfl
  destroy := scTotCl_destroy hE hI hW1 hL

/-- Partial validity on runs and hereditary total validity share one moded interface. -/
def scRunsTotClSafety : Specified.Ref.Safety.Moded T Sg.lift where
  rel
    | .part => Specified.Ref.scRunsSafetyPart hE hI hW1 hL hSg
    | .tot => scTotClSafety hE hI hW1 hL hSg
  forget := scTotCl_validAt_runs

end

end SSA.V5f8fd950.Ref
