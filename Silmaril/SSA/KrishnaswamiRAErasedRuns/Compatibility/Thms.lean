module

public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.RAErasedRuns.Thms

/-! Compare Neel Krishnaswami's RA-R1 at `63e9a0d7` with Silmaril's
independent construction. The identities preserve the whole structures. -/

public section

namespace SSA.RAErasedRuns

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : RAV.Over I.Mt Mem) (T : ThrModel I.toInterpretation N)

/-- Identify the partial relations, including the representation of holdings. -/
theorem raRuns_eq : SSA.Ref.raRuns R T = raRuns R T := rfl

/-- Both sections lift the same SC part to the same native holding. -/
theorem raSectRuns_eq : SSA.Ref.raSectRuns R T = raSectRuns R T := rfl

variable {T} {Sg : Specs I.toInterpretation} (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

theorem partialSafety_eq :
    SSA.Ref.raRunsSafetyPart (T := T) R hs = partialSafety R hs := rfl

theorem safety_eq : SSA.Ref.raRunsSafety (T := T) R hs = safety R hs := rfl

/-- Apply native closed adequacy to the partial region clause of the
author's judgment. No threadwise proof or condition on the enabled rules
is required once the semantic premise is known. -/
theorem triple_of_semInOrder
    {𝓔 : CEffAlg T} {E : Bool → SSA.SC.EqSemRuns T} {X : S.Ty}
    {F : CAssn T [X]} {φ : Fx} {G : CAssn T []} {ε : 𝓔.E []}
    {r : CTm T [] .nil (.arr X) .reg} {Pre : Set W}
    (h : V4b3f8f5b.Ref.CJudg.SemInOrder (SSA.Ref.raRunsSafety R hs) E
      (.reg .part (.arr X F φ) r G ε))
    (input : ∀ w ∈ Pre, ((w, emp), Obs.obs ⊤ ∅) ∈ G.sat PUnit.unit) :
    R.PoolTripleV (St.init (r.den PUnit.unit).forget) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost F (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple R h.1 input

end SSA.RAErasedRuns
