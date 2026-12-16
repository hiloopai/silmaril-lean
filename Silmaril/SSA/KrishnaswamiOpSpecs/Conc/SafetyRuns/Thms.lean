module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetySC.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.StepRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SafetyRuns.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-! ## The instance -/

section

variable {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- **Validity on runs is a safety relation of the partial mode**, for a model that is equivariant
and has (W1), whose actions invent no name and are local, and specifications that are valid: the
hypotheses of `scSafetyPart`. -/
def scRunsSafetyPart : Safety T Sg.lift .part where
  toSafeRel := scRuns T
  knMono := scRuns_knMono
  ret := scRuns_ret
  cons := scRuns_cons
  seq := scRuns_seq hE hW1 hI hL
  frame := scRuns_frame hW1
  forget := scRuns_forget hE hW1
  loop _ := scRuns_loop hE hW1 hI hL
  loopT h := nomatch h
  op := scRuns_op hE hW1 hI hL hSg
  observe := scRuns_observe hE hW1 hI hL
  fork _ := scRuns_fork hE hW1 hI hL
  forkT h := nomatch h
  join _ := scRuns_join hE hW1 hI hL
  joinT h := nomatch h
  detach := scRuns_detach hE hW1 hI hL
  newlock := scRuns_newlock hE hW1 hI hL
  acquire := scRuns_acquire hE hW1 hI hL
  release := scRuns_release hE hW1 hI hL
  destroy := scRuns_destroy hE hW1 hI hL

/-- **The moded safety relation with validity on runs at the partial mode.**  The total mode has
the relation of today (`scSafetyTot`).  What is valid in the total mode is safe, and so valid on
runs. -/
def scRunsSafety : Safety.Moded T Sg.lift where
  rel
    | .part => scRunsSafetyPart hE hI hW1 hL hSg
    | .tot => scSafetyTot hE hI hW1 hL hSg
  forget := fun h => scPart_validAt_runs (scTot_forget h)

end

end Ref

end SSA.Specified
