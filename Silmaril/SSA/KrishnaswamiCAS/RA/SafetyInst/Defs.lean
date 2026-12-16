module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyLaws.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyStep.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyThread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.SafetyModes.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# RA-safety is a safety relation (notes/concurrent/safety.md 4.4, ra/cas.md 5.2)

The instance of the interface of `Conc/SafetyNode.lean` for the RA model of step 1, and (RA-T1)
from the generic soundness (`CDerOn.soundIn`).

* `raSafetyPart R hSg`: **RA-safety in the partial mode is a safety relation**.  The laws and the
  clauses of the thread nodes are those of `RSafeD`, with no use of SC safety.  The clause of an
  action carries its specification, which is a triple on the SC machine, to the RA machine
  (`RA/SafetyStep.lean`).
* `raTot R T`, `raSafetyTot`: the relation of the total mode is the SC one read through the
  erasure (`Safety.comap`, `Conc/SafetyModes.lean`).  RA-safety with levels (`RSafeDTot`) has not the laws natively; it is this relation at
  the known holdings by (RA-C) with levels (`rValidRegT_iff`).
* `raPart_validAt_iff`: (RA-C) for validity: valid in the RA relation exactly if valid in SC.
* `raSafety R hSg`: **the moded safety relation of RA**.  `raSafety_safeIn_iff`,
  `raSafety_toSC`, `raPart_roInv`, `raTot_roInv`: what a rule of equality and `ro-inv` ask of the
  relation, from (RA-C).
* `CDerOn.sound_ra`: **(RA-T1)**, a derivable judgement is RA-valid: `CDerOn.soundIn` at
  `raSafety`.  `RAV.sound_ra_std`: at the standard model.

What still goes through (RA-C): the total mode, the rule `forget-↓`, `ro-inv`, and the two sides
of an equation.  A typing of the partial mode derived without them is RA-valid by the laws and the
clauses of RA-safety alone.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-! ## The relations of RA -/

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

/-- The relation of RA in the total mode: the SC one, read through the erasure. -/
noncomputable def raTot (T : ThrModelD16 I) : SafeRel T :=
  (scTot T).comap (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn

/-- The erasure keeps "known", and the lift of an SC part at its view is a section of it. -/
noncomputable def raSect (T : ThrModelD16 I) :
    (scTot T).Sect (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := fun hK => (R.supp_eraseP _).trans hK.2.2
  g := fun q => (R.vlift q.1.1, liftL R q)
  fg := fun q => eraseL_liftL R q
  gkn := fun {_ q} hK =>
    ⟨R.cur_lift q.1.1, ((R.supp_vlift q.1.1).trans (RAV.supp_fst_subset q.1)).trans hK,
      (Finset.subset_of_eq (R.supp_liftP q.1)).trans hK⟩
  mono := fun h hK => raPart_knMono h hK

/-- The same section, for the relation of SC in the partial mode. -/
noncomputable def raSectPart (T : ThrModelD16 I) :
    (scPart T).Sect (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := (raSect R T).kn
  g := (raSect R T).g
  fg := (raSect R T).fg
  gkn := (raSect R T).gkn
  mono := (raSect R T).mono

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

/-! ## The instances -/

section

variable (R) {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- **RA-safety in the partial mode is a safety relation.** -/
noncomputable def raSafetyPart : Safety T Sg .part where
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
noncomputable def raSafetyTot : Safety T Sg .tot :=
  (scSafetyTot (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R) hSg).comap (raSect R T)

end

end Ref

end SSA
