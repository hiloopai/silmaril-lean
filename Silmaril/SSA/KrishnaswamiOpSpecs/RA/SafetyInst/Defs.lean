module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyLaws.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.RA.SafetyStep.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyThread.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyModes.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-! ## The relations of RA -/

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

/-! ## The instances -/

section

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- **RA-safety in the partial mode is a safety relation.** -/
noncomputable def raSafetyPart : Safety T Sg.lift .part where
  toSafeRel := raPart R T
  knMono := raPart_knMono
  ret := raPart_ret
  cons := raPart_cons
  seq := raPart_seq
  frame := raPart_frame
  forget := raPart_forget
  loop _ := raPart_loop
  loopT h := nomatch h
  op := raPart_op hSg
  observe := raPart_observe
  fork _ := raPart_fork
  forkT h := nomatch h
  join _ := raPart_join
  joinT h := nomatch h
  detach := raPart_detach
  newlock := raPart_newlock
  acquire := raPart_acquire
  release := raPart_release
  destroy := raPart_destroy

/-- The relation of the total mode: the safety relation of SC, read through the erasure. -/
noncomputable def raSafetyTot : Safety T Sg.lift .tot :=
  (scSafetyTot (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R) hSg).comap (raSect R T)

/-- **The moded safety relation of RA.** -/
noncomputable def raSafety : Safety.Moded T Sg.lift where
  rel
    | .part => raSafetyPart R hSg
    | .tot => raSafetyTot R hSg
  forget := fun {_ Post s c A} h =>
    raPart_validAt_iff.2
      (scTot_forget (raTot_validAt_iff.1 (show (raTot R T).ValidAt Post s c A from h)))

end

end Ref

end SSA.Specified
