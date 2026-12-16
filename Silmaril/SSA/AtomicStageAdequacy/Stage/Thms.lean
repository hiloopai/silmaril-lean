module

public import Silmaril.SSA.AtomicStageAdequacy.Stage.Defs
public import Silmaril.SSA.MixedSCBounds.Stage.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOld.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Stage

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open SSA.Designated.RAV.Atomic (interp erasure aPart curC_mem)
open SSA.Designated.Ref (ThrModel PostL PostSupp poolPost supports_poolPost)
open Silmaril.SSA.MixedSCBounds (sc)
open scoped Pointwise ProdAlg

variable {𝔸 Fam Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {Q : Set (X × Part 𝔸 (StW 𝔸 Fam) Fml)}

/-- Currentness is required of the main part only. -/
theorem postView_iff [Nominal 𝔸 Fml] {x : X} {V : RA.View 𝔸} {p : Mem 𝔸} :
    (x, V, p) ∈ postView Q ↔ ∃ t : APart 𝔸 Fam Fml,
      ((x, (erasure 𝔸 Fam).eraseP t) ∈ Q ∧ CurC V t.1) ∧ SSA.Sub t.1.1 p :=
  postRA_iff

theorem postSC_iff {x : X} {h : Heap 𝔸} :
    (x, h) ∈ postSC Q ↔ ∃ t : Part 𝔸 (StW 𝔸 Fam) Fml, (x, t) ∈ Q ∧ SSA.Sub t.1.1 h :=
  Proofs.SSA.AtomicStageAdequacy.postSC_iff

theorem supports_postSC [Nominal 𝔸 Fml] [Nominal 𝔸 X] {D : Set 𝔸} (hs : Supports D Q) : Supports D (postSC Q) :=
  Proofs.SSA.AtomicStageAdequacy.supports_postSC hs

theorem postSC_of_postView [Nominal 𝔸 Fml] {x : X} {V : RA.View 𝔸} {p : Mem 𝔸}
    (h : (x, V, p) ∈ postView Q) : (x, erase p) ∈ postSC Q :=
  Proofs.SSA.AtomicStageAdequacy.postSC_of_postView h

/-- Fault freedom stated directly on the physical pools. The SC
claim is for the projection of the very same framed input. -/
theorem Triples.not_faults [Nominal 𝔸 Fml] [Nominal 𝔸 X]
    {c : SSA.Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X} {P : Set (Heap 𝔸)}
    (h : Triples c P Q) {V : RA.View 𝔸} {p g m : Mem 𝔸} (hp : erase p ∈ P) (hc : Cur V p)
    (hj : Join p g m) :
    ¬ RPoolFaults (machW 𝔸 Fam) (St.init (Tree.forget c), Views.init V) m ∧
      ¬ (MixedSCBounds.sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolFaults
        (St.init (Tree.forget c)) (erase m) :=
  ⟨(h.ra V p g m ⟨hp, hc⟩ hj).1, mt (Machine.faults_run_iff (MixedSCBounds.sc_equivariant Fam _)).mpr
    (h.sc _ hp _ _ (erase_join hj)).1⟩

variable {N : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) N} [Nonempty T.Fml]
  {app : Fam → Val 𝔸 → T.Fml} {l : sig.LTy} {Post : PostL T l}
  {s : Finset 𝔸} {c : T.Tr ((interp 𝔸 Fam).lab l)} {A : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)}
  {Pre : Set (Heap 𝔸)} {o : Obs}

/-- Obtain the world for framed_exit or matched_frame at a
particular input. The frame need not be current. -/
theorem valid_world (hv : (aPart T app).ValidAt Post s c A) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (((erase p, emp), emp), o) ∈ A) (hc : Cur V p) (hj : Join p g m) :
    ∃ D d, AGoodW ((erasure 𝔸 Fam).semUp T.sem) app
      ((erasure 𝔸 Fam).upQ (fun _ => poolPost Post o)) (fun _ => ∅) (bare Fam T.Fml g) D
      (St.init (Tree.forget c)) (Views.init V) m d (bare Fam T.Fml m) :=
  Proofs.SSA.AtomicStageAdequacy.valid_world hv hp hc hj

/-- From stage validity to the physical RA pool. The input holds
heap only. There is no support or currentness test on its frame. -/
theorem valid_ra (hv : (aPart T app).ValidAt Post s c A)
    (hp : ∀ h ∈ Pre, (((h, emp), emp), o) ∈ A) :
    RPoolTripleV (machW 𝔸 Fam) (St.init (Tree.forget c)) ((over 𝔸).upPre Pre)
      (postView (poolPost Post o)) :=
  Proofs.SSA.AtomicStageAdequacy.valid_ra hv hp

/-- The strong SC result of a valid tree has a fresh representative
realized on both schedulers. The post holds outside the history frame. -/
theorem valid_matched (hv : (aPart T app).ValidAt Post s c A) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (((erase p, emp), emp), o) ∈ A) (hc : Cur V p) (hj : Join p g m)
    {B : Finset 𝔸} {x : (interp 𝔸 Fam).lab l} {w : Heap 𝔸}
    (hx : (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits (St.init (Tree.forget c)) (erase m) B x w)
    (F : Finset 𝔸) :
    ∃ C y U p' n, Res.mk B (x, w) = Res.mk C (y, erase n) ∧
      (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits (St.init (Tree.forget c)) (erase m) C y (erase n) ∧
      RPoolExitsV (machW 𝔸 Fam) (St.init (Tree.forget c), Views.init V) m C y U n ∧
      Disjoint C F ∧ V ≤ U ∧ Join p' g n ∧ (y, U, p') ∈ postView (poolPost Post o) :=
  Proofs.SSA.AtomicStageAdequacy.valid_matched hv hp hc hj hx F

/-- Support of the logical return family suffices to give the
strong SC triple as well. Typed stoups have this support. -/
theorem valid_triples (hv : (aPart T app).ValidAt Post s c A)
    (hp : ∀ h ∈ Pre, (((h, emp), emp), o) ∈ A) {D : Finset 𝔸} (hs : PostSupp D Post) :
    Triples c Pre (poolPost Post o) :=
  Proofs.SSA.AtomicStageAdequacy.valid_triples hv hp hs

end Silmaril.SSA.AtomicStageAdequacy
