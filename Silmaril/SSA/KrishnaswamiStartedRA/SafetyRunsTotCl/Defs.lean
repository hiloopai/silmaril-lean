module

public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClSafety.Defs

/-!
# Guarded hereditary total safety on RA holdings

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/SafetyRunsTotCl.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
Totality tests the SC closure guarded by fitting starts. See the
[guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

@[expose] public section
namespace SSA.V933cfb5a.Ref

open Designated Designated.Ref Designated.SC Nom SepAlg
open _root_.SSA.V5f8fd950.Ref (scTotCl scTotClSafety scTotCl_validAt_runs)
open V63e9a0d7.Ref (raRunsSafetyPart raRuns_validAt_iff)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)

/-- Use the view and owned part to check knowledge, and the erased part to test SC T⇓. -/
noncomputable def raTotCl (T : ThrModel I.toInterpretation 𝒩) : Designated.Ref.SafeRel T :=
  (scTotCl T).comap (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn

/-- The current lift of an SC part is a section of erasure at the same bound on known names. -/
noncomputable def raSectTotCl (T : ThrModel I.toInterpretation 𝒩) :
    (scTotCl T).Sect (fun ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := (raSect R T).kn
  g := (raSect R T).g
  fg := (raSect R T).fg
  gkn := (raSect R T).gkn
  mono := (raSect R T).mono

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

/-- Validity is preserved and reflected at each tree, name bound and pre/postcondition. -/
theorem raTotCl_validAt_iff : (raTotCl R T).ValidAt Post s c A ↔ (scTotCl T).ValidAt Post s c A :=
  (raSectTotCl R T).validAt

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- Pull the hereditary SC safety structure back along the section. -/
noncomputable def raTotClSafety : Specified.Ref.Safety T Sg.lift .tot :=
  (scTotClSafety (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R) hSg).comap (raSectTotCl R T)

/-- The partial mode checks erased runs. Forgetting T⇓ gives that partial validity. -/
noncomputable def raRunsTotClSafety : Specified.Ref.Safety.Moded T Sg.lift where
  rel
    | .part => raRunsSafetyPart R hSg
    | .tot => raTotClSafety R hSg
  forget := fun {_ Post s c A} h =>
    raRuns_validAt_iff.2 (scTotCl_validAt_runs
      (raTotCl_validAt_iff.1 (show (raTotCl R T).ValidAt Post s c A from h)))

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- Compare regions at all environments. -/
theorem raTotCl_validReg_sc {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (raTotCl R T).ValidReg L r P ↔ (scTotCl T).ValidReg L r P :=
  forall_congr' fun _ => raTotCl_validAt_iff

/-- Compare labels at all environments and incoming values. -/
theorem raTotCl_validLab_sc {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    (raTotCl R T).ValidLab L t M ↔ (scTotCl T).ValidLab L t M :=
  forall_congr' fun _ => forall_congr' fun _ => raTotCl_validAt_iff

end SSA.V933cfb5a.Ref
