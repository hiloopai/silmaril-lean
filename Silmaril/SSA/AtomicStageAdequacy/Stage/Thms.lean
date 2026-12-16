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

variable {N : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) N} [Nonempty T.Fml]
  {app : Fam → Val 𝔸 → T.Fml} {l : sig.LTy} {Post : PostL T l}
  {s : Finset 𝔸} {c : T.Tr ((interp 𝔸 Fam).lab l)} {A : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)}
  {Pre : Set (Heap 𝔸)} {o : Obs}

/-- From stage validity to the physical RA pool. The input holds
heap only. There is no support or currentness test on its frame. -/
theorem valid_ra (hv : (aPart T app).ValidAt Post s c A)
    (hp : ∀ h ∈ Pre, (((h, emp), emp), o) ∈ A) :
    RPoolTripleV (machW 𝔸 Fam) (St.init (Tree.forget c)) ((over 𝔸).upPre Pre)
      (postView (poolPost Post o)) :=
  Proofs.SSA.AtomicStageAdequacy.valid_ra hv hp

/-- Support of the logical return family suffices to give the
strong SC triple as well. Typed stoups have this support. -/
theorem valid_triples (hv : (aPart T app).ValidAt Post s c A)
    (hp : ∀ h ∈ Pre, (((h, emp), emp), o) ∈ A) {D : Finset 𝔸} (hs : PostSupp D Post) :
    Triples c Pre (poolPost Post o) :=
  Proofs.SSA.AtomicStageAdequacy.valid_triples hv hp hs

end Silmaril.SSA.AtomicStageAdequacy
