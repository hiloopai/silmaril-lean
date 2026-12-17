module

public import Silmaril.SSA.KrishnaswamiSoundRuns.RA.SafetyInstRuns.Thms

/-! Neel Krishnaswami's proposed RA-R1, with partial SC validity on runs read through erasure. -/

@[expose] public section

namespace SSA.RAErasedRuns

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : RAV.Over I.Mt Mem) {T : ThrModel I.toInterpretation N}
  {Sg : Specs I.toInterpretation} (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- Retain the RA holdings and their currency and name tests. Interpret
partial safety by validity on SC runs of the erased part. -/
noncomputable def raRuns (T : ThrModel I.toInterpretation N) : Designated.Ref.SafeRel T :=
  (scRuns T).comap (fun ρ : RA.View A × LPart A Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn

/-- The same section as for total RA safety. The SC holding and its
knowledge requirement are unchanged. -/
noncomputable def raSectRuns (T : ThrModel I.toInterpretation N) :
    (scRuns T).Sect (fun ρ : RA.View A × LPart A Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := (raSect R T).kn
  g := (raSect R T).g
  fg := (raSect R T).fg
  gkn := (raSect R T).gkn
  mono := (raSect R T).mono

/-- The section both preserves and reflects validity, including its initial name bound. -/
theorem validAt_iff {l : S.LTy} {Q : PostL T l} {D : Finset A} {c : T.Tr (I.lab l)}
    {P : Set (LPart A W T.Fml)} :
    (raRuns R T).ValidAt Q D c P ↔ (scRuns T).ValidAt Q D c P :=
  (raSectRuns R T).validAt

/-- The partial relation satisfies all the structural safety laws. -/
noncomputable def partialSafety : Specified.Ref.Safety T Sg.lift .part :=
  (Specified.Ref.scRunsSafetyPart (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hs).comap (raSectRuns R T)

/-- Only the partial interpretation changes. Total safety and its obligation
test are those of the existing RA model. -/
noncomputable def safety : Specified.Ref.Safety.Moded T Sg.lift where
  rel
    | .part => partialSafety R hs
    | .tot => Specified.Ref.raSafetyTot R hs
  forget := fun h => (validAt_iff R).mpr (scPart_validAt_runs (scTot_forget (raTot_validAt_iff.mp h)))

variable
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {r u : CTm T Γ ξ l .reg} {t v : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}

/-- At each admitted environment, SC validity on runs characterizes the
partial RA interpretation exactly. -/
theorem region_iff :
    (raRuns R T).ValidReg L r P ↔ (scRuns T).ValidReg L r P :=
  forall_congr' fun _ => validAt_iff R

/-- For a label the name bound also includes the incoming value. -/
theorem label_iff :
    (raRuns R T).ValidLab L t M ↔ (scRuns T).ValidLab L t M :=
  forall_congr' fun _ => forall_congr' fun _ => validAt_iff R

end SSA.RAErasedRuns
