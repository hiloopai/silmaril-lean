module

public import Silmaril.SSA.KrishnaswamiValidity.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyModes.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyLaws.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyStep.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyThread.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-! ## The relations of RA -/

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

/-- The relation of RA in the total mode: the SC one, read through the erasure. -/
noncomputable def raTot (T : ThrModel I.toInterpretation 𝒩) : SafeRel T :=
  (scTot T).comap (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn

/-- The erasure keeps "known", and the lift of an SC part at its view is a section of it. -/
noncomputable def raSect (T : ThrModel I.toInterpretation 𝒩) :
    (scTot T).Sect (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := fun hK => (R.supp_eraseP _).trans hK.2.2
  g := fun q => (R.vlift q.1.1, liftL R q)
  fg := fun q => eraseL_liftL R q
  gkn := fun {D q} hK => by
    have hK' : supp (𝔸 := 𝔸) q.1 ⊆ D := hK
    refine ⟨R.cur_lift q.1.1, ((R.supp_vlift q.1.1).trans (RAV.supp_fst_subset q.1)).trans hK', ?_⟩
    show supp (𝔸 := 𝔸) (R.liftP q.1) ⊆ D
    rw [R.supp_liftP]
    exact hK'
  mono := fun h hK => raPart_knMono h hK

/-- The same section, for the relation of SC in the partial mode. -/
noncomputable def raSectPart (T : ThrModel I.toInterpretation 𝒩) :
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

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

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

end SSA.Designated
