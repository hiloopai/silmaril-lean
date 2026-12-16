module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetySC.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.ThreadParts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SafetySC.lean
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

/-! ## The instances -/

section

variable {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- **SC safety in the partial mode is a safety relation.** -/
def scSafetyPart : Safety T Sg.lift .part where
  toSafeRel := scPart T
  knMono := scPart_knMono
  ret := scPart_ret
  cons := scPart_cons
  seq := scPart_seq hE hW1
  frame := scPart_frame hW1
  forget := scPart_forget hE hW1
  loop _ := scPart_loop hE hW1
  loopT h := nomatch h
  op := scPart_op hE hW1 hI hL hSg
  observe := scPart_observe hE hW1
  fork _ := scPart_fork hW1
  forkT h := nomatch h
  join _ := scPart_join hW1
  joinT h := nomatch h
  detach := scPart_detach hW1
  newlock := scPart_newlock hW1
  acquire := scPart_acquire hW1
  release := scPart_release hW1
  destroy := scPart_destroy hW1

/-- **SC safety in the total mode is a safety relation.** -/
def scSafetyTot : Safety T Sg.lift .tot where
  toSafeRel := scTot T
  knMono := scTot_knMono
  ret := scTot_ret
  cons := scTot_cons
  seq := scTot_seq hE hW1
  frame := scTot_frame hW1
  forget := scTot_forget_names hE hW1
  loop h := nomatch h
  loopT _ := scTot_loopT hE hW1
  op := scTot_op hE hW1 hI hL hSg
  observe := scTot_observe hE hW1
  fork h := nomatch h
  forkT _ := scTot_fork hW1
  join h := nomatch h
  joinT _ := scTot_join hW1
  detach := scTot_detach hW1
  newlock := scTot_newlock hW1 rfl
  acquire := scTot_acquire hW1 rfl
  release := scTot_release hW1 rfl
  destroy := scTot_destroy hW1

/-- **The moded safety relation of SC.** -/
def scSafety : Safety.Moded T Sg.lift where
  rel
    | .part => scSafetyPart hE hI hW1 hL hSg
    | .tot => scSafetyTot hE hI hW1 hL hSg
  forget := scTot_forget

end

end Ref

end SSA.Specified
