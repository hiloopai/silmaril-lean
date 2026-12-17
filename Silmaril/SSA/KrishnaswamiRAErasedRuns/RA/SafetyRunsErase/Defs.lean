module

public import Silmaril.SSA.KrishnaswamiDetRuns.RA.SafetyInstOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRunsErase.lean
   Revision 63e9a0d7f722db5903860cc7a6fef1b6679a1658. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V63e9a0d7

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : _root_.SSA.RAV.Over I.Mt Mem)

/-- Keep native holdings and known names. Check partial SC validity on the erased part. -/
noncomputable def raRuns (T : ThrModel I.toInterpretation 𝒩) : Designated.Ref.SafeRel T :=
  (scRuns T).comap (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn

/-- The section lifts each SC part with the same knowledge requirement. -/
noncomputable def raSectRuns (T : ThrModel I.toInterpretation 𝒩) :
    (scRuns T).Sect (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := (raSect R T).kn
  g := (raSect R T).g
  fg := (raSect R T).fg
  gkn := (raSect R T).gkn
  mono := (raSect R T).mono

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

/-- The section reflects as well as preserves validity at the given reservation. -/
theorem raRuns_validAt_iff : (raRuns R T).ValidAt Post s c A ↔ (scRuns T).ValidAt Post s c A :=
  (raSectRuns R T).validAt

/-- Native threadwise safety implies validity on the erased runs. -/
theorem raPart_validAt_runs (h : (raPart R T).ValidAt Post s c A) :
    (raRuns R T).ValidAt Post s c A :=
  raRuns_validAt_iff.2 (scPart_validAt_runs (raPart_validAt_iff.1 h))

/-- The partial relation is a lower set of SC return refinement at the erased part. -/
theorem raRuns_sub_leRet :
    (raRuns R T).Sub fun D c c' (ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml) =>
      _root_.SSA.Pool.LeRet I.Mt T.sem D c c' (eraseL R ρ.2).1 :=
  fun hK hle h => scRuns_sub_leRet R.sc_w1 ((raSectRuns R T).kn hK) hle h

section

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- Pull the partial safety structure back along the section. -/
noncomputable def raRunsSafetyPart : Specified.Ref.Safety T Sg.lift .part :=
  (Specified.Ref.scRunsSafetyPart (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R) hSg).comap (raSectRuns R T)

/-- Use erased runs in partial mode and the existing RA relation in total mode. -/
noncomputable def raRunsSafety : Specified.Ref.Safety.Moded T Sg.lift where
  rel
    | .part => raRunsSafetyPart R hSg
    | .tot => Specified.Ref.raSafetyTot R hSg
  forget := fun {_ Post s c A} h =>
    raRuns_validAt_iff.2 (scPart_validAt_runs
      (scTot_forget (raTot_validAt_iff.1 (show (raTot R T).ValidAt Post s c A from h))))

variable {𝓔 : CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- Compare region validity at every environment. -/
theorem raRuns_validReg_sc {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (raRuns R T).ValidReg L r P ↔ (scRuns T).ValidReg L r P :=
  forall_congr' fun _ => raRuns_validAt_iff

/-- Compare label validity, reserving the names of the incoming value as well. -/
theorem raRuns_validLab_sc {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    (raRuns R T).ValidLab L t M ↔ (scRuns T).ValidLab L t M :=
  forall_congr' fun _ => forall_congr' fun _ => raRuns_validAt_iff

variable {R}

/-- Partial read-only invariance uses the lockset-free side condition. -/
theorem raRuns_roInvAtR : V4b3f8f5b.Ref.SafeRel.RoInvAtR (raRuns R T) .part :=
  fun hv he hro hlf φ =>
    (raRuns_validReg_sc R).2
      (V4b3f8f5b.Ref.scRuns_roInvAtR R.sc_w1 ((raRuns_validReg_sc R).1 hv) he hro hlf φ)

/-- In total mode supply SC read-only invariance. -/
theorem raTot_roInvAtR (h : V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot) :
    V4b3f8f5b.Ref.SafeRel.RoInvAtR (raTot R T) .tot :=
  fun hv he hro hlf φ =>
    (raTot_validReg_sc R).2 (h ((raTot_validReg_sc R).1 hv) he hro hlf φ)

end

end Ref

end SSA.V63e9a0d7
