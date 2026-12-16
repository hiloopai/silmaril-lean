module

public import Silmaril.SSA.AtomicStageAdequacy.Stage.Defs
public import Silmaril.SSA.MixedSCBounds.Stage.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOld.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open SSA.Designated.RAV.Atomic (interp erasure aPart curC_mem)
open SSA.Designated.Ref (ThrModel PostL PostSupp poolPost supports_poolPost)
open Silmaril.SSA.MixedSCBounds (sc)
open scoped Pointwise ProdAlg

variable {𝔸 Fam Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {Q : Set (X × Part 𝔸 (StW 𝔸 Fam) Fml)}

theorem postSC_iff {x : X} {h : Heap 𝔸} :
    (x, h) ∈ postSC Q ↔ ∃ t : Part 𝔸 (StW 𝔸 Fam) Fml, (x, t) ∈ Q ∧ SSA.Sub t.1.1 h := by
  constructor
  · rintro ⟨_, w, τ, ht, r, hj⟩
    exact ⟨(w, τ), ht, r.1, hj.1⟩
  · rintro ⟨t, ht, r, hj⟩
    exact ⟨t.1.2, t.1, t.2, ht, (r, emp), hj, join_comm (join_emp _)⟩

theorem supports_postSC [Nominal 𝔸 Fml] [Nominal 𝔸 X] {D : Set 𝔸} (hs : Supports D Q) : Supports D (postSC Q) := by
  refine supports_set ?_
  rintro π hπ ⟨x, w⟩ ⟨cells, hw⟩
  exact ⟨π • cells, (Machine.supports_plus hs).smul_mem hπ hw⟩

theorem postSC_of_postView [Nominal 𝔸 Fml] {x : X} {V : RA.View 𝔸} {p : Mem 𝔸}
    (h : (x, V, p) ∈ postView Q) : (x, erase p) ∈ postSC Q := by
  obtain ⟨t, ⟨ht, _⟩, r, hj⟩ := postRA_iff.mp h
  exact postSC_iff.mpr ⟨_, ht, erase r, erase_join hj⟩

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
      (St.init (Tree.forget c)) (Views.init V) m d (bare Fam T.Fml m) := by
  let q := bare Fam T.Fml p
  refine bare_world (Q := (erasure 𝔸 Fam).upQ (fun _ => poolPost Post o) ∅)
    (K := s ∪ supp V ∪ supp q) hj ?_
  intro D hd
  obtain ⟨hsv, hq⟩ := Finset.union_subset_iff.mp hd
  obtain ⟨hs, hV⟩ := Finset.union_subset_iff.mp hsv
  have h := Silmaril.SSA.MixedSCBounds.stage_safe_iff.mp (hv (V, q, o) hp D hs ⟨curC_mem hc, hV, hq⟩)
  rw [Silmaril.SSA.MixedDerivations.safe_eq] at h
  exact h

/-- From stage validity to the physical RA pool. The input holds
heap only. There is no support or currentness test on its frame. -/
theorem valid_ra (hv : (aPart T app).ValidAt Post s c A)
    (hp : ∀ h ∈ Pre, (((h, emp), emp), o) ∈ A) :
    RPoolTripleV (machW 𝔸 Fam) (St.init (Tree.forget c)) ((over 𝔸).upPre Pre)
      (postView (poolPost Post o)) := by
  apply world_triple (sem := (erasure 𝔸 Fam).semUp T.sem) (app := app)
  exact fun _ _ _ _ h hj => valid_world hv (hp _ h.1) h.2 hj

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
      Disjoint C F ∧ V ≤ U ∧ Join p' g n ∧ (y, U, p') ∈ postView (poolPost Post o) := by
  obtain ⟨D, d, hw⟩ := valid_world hv hp hc hj
  obtain ⟨C, y, U, _, t, own, whole, eq, hs, hr, hd, hu, _, hf, ⟨r, ht⟩, hq⟩ :=
    matched_frame (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) (c := (_, _)) hw hx F
  exact ⟨C, y, U, own.1.1, whole.1.1, eq, hs, hr, hd, hu, hf.1.1,
    postRA_iff.mpr ⟨t, hq, r.1.1, ht.1.1⟩⟩

/-- Support of the logical return family suffices to give the
strong SC triple as well. Typed stoups have this support. -/
theorem valid_triples (hv : (aPart T app).ValidAt Post s c A)
    (hp : ∀ h ∈ Pre, (((h, emp), emp), o) ∈ A) {D : Finset 𝔸} (hs : PostSupp D Post) :
    Triples c Pre (poolPost Post o) := by
  have hr := valid_ra hv hp
  exact ⟨hr, sc_triple hr ⟨D, supports_postSC (supports_poolPost hs o)⟩
    (fun _ _ _ h => postSC_of_postView h)⟩

end Silmaril.Proofs.SSA.AtomicStageAdequacy
