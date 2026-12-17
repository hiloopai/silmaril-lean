module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Defs
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms

/-!
# Total validity on release–acquire holdings

Independent realization of Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/total-runs.md` §10.8 at `aa55df56`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/native-ra-total.md`.
-/

@[expose] public section
namespace SSA.NativeRATotal
open Designated Designated.Ref Designated.SC Nom SepAlg RAV
open scoped Pointwise ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : Over I.Mt Mem) {T : ThrModel I.toInterpretation N}

/-- T⇓ on a current owned RA part. Test the hereditary SC relation through
erasure at every ceiling and lockset allowed by the obligation. -/
noncomputable def raTotCl (T : ThrModel I.toInterpretation N) : Designated.Ref.SafeRel T :=
  (SSA.Ref.scTotCl T).comap (fun ρ : RA.View A × LPart A Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn

/-- T↓ on the same RA holdings. One total SC witness per holding and
reservation must serve all allowed ceilings and locksets there. -/
noncomputable def raTotBelow (T : ThrModel I.toInterpretation N) : Designated.Ref.SafeRel T :=
  (SSA.Ref.scTotBelow T).comap (fun ρ : RA.View A × LPart A Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn

/-- Krishnaswami's current lift within the same bound on known names. -/
noncomputable def sectCl (T : ThrModel I.toInterpretation N) :
    (SSA.Ref.scTotCl T).Sect
      (fun ρ : RA.View A × LPart A Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := (raSect R T).kn
  g := (raSect R T).g
  fg := (raSect R T).fg
  gkn := (raSect R T).gkn
  mono := (raSect R T).mono

/-- Krishnaswami's current lift within the same bound on known names. -/
noncomputable def sectBelow (T : ThrModel I.toInterpretation N) :
    (SSA.Ref.scTotBelow T).Sect
      (fun ρ : RA.View A × LPart A Mem T.Fml => eraseL R ρ.2) (raPart R T).Kn where
  kn := (raSect R T).kn
  g := (raSect R T).g
  fg := (raSect R T).fg
  gkn := (raSect R T).gkn
  mono := (raSect R T).mono

variable {l : S.LTy} {Post : PostL T l} {D : Finset A} {c : T.Tr (I.lab l)}
  {P : Set (LPart A W T.Fml)}

/-- Validity at a fixed tree, reservation and pre/post is preserved and reflected. -/
theorem hereditary_iff : (raTotCl R T).ValidAt Post D c P ↔ (SSA.Ref.scTotCl T).ValidAt Post D c P :=
  (sectCl R T).validAt

/-- Validity at a fixed tree, reservation and pre/post is preserved and reflected. -/
theorem pointwise_iff : (raTotBelow R T).ValidAt Post D c P ↔ (SSA.Ref.scTotBelow T).ValidAt Post D c P :=
  (sectBelow R T).validAt

/-- The pointwise witness suffices for hereditary closure. -/
theorem pointwise_hereditary (h : (raTotBelow R T).ValidAt Post D c P) :
    (raTotCl R T).ValidAt Post D c P :=
  (hereditary_iff R).2 (SSA.Ref.scTotBelow_validAt_cl ((pointwise_iff R).1 h))

variable {Γ : Ctx S} {ξ : Comp Γ} {k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {r : CTm T Γ ξ l .reg} {t : CTm T Γ ξ l (.lab k)} {G : CAssn T Γ}

theorem hereditary_region_iff :
    (raTotCl R T).ValidReg L r G ↔ (SSA.Ref.scTotCl T).ValidReg L r G :=
  forall_congr' fun _ => hereditary_iff R

theorem hereditary_label_iff :
    (raTotCl R T).ValidLab L t M ↔ (SSA.Ref.scTotCl T).ValidLab L t M :=
  forall_congr' fun _ => forall_congr' fun _ => hereditary_iff R

theorem pointwise_region_iff :
    (raTotBelow R T).ValidReg L r G ↔ (SSA.Ref.scTotBelow T).ValidReg L r G :=
  forall_congr' fun _ => pointwise_iff R

theorem pointwise_label_iff :
    (raTotBelow R T).ValidLab L t M ↔ (SSA.Ref.scTotBelow T).ValidLab L t M :=
  forall_congr' fun _ => forall_congr' fun _ => pointwise_iff R

end SSA.NativeRATotal
