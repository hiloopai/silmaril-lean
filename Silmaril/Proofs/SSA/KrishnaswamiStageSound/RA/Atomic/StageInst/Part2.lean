module

public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageInst.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A state with the cell `c ↦ v` below it has `v` at `c`. -/
private theorem val_of_sub_ptW {c : 𝔸} {v : Val 𝔸} {z : Part 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸)}
    (h : Sub (ptW c v) z) : z.1.1.val c = some v := by
  obtain ⟨r, hr⟩ := h
  have hj : Join (Heap.single c v) r.1.1 z.1.1 := join_comm hr.1.1
  exact Heap.join_val hj (by rw [Heap.single_val, ite_eq_left rfl])

theorem proof_iapp_precise (Q : Counting.IFam 𝔸) (u : Val 𝔸) : Precise (isemW (𝔸 := 𝔸)) (Counting.iapp Q u) := by
  have hbit : ∀ c : 𝔸, Precise (isemW (𝔸 := 𝔸)) (.bit c) := by
    rintro c z p p' ⟨b, -, rfl⟩ ⟨b', -, rfl⟩ hs hs'
    obtain rfl : b = b' := Option.some.inj ((val_of_sub_ptW hs).symm.trans (val_of_sub_ptW hs'))
    rfl
  have hpts : ∀ (c : 𝔸) (v : Val 𝔸), Precise (isemW (𝔸 := 𝔸)) (.pts c v) :=
    fun c v z p p' hp hp' _ _ => (show p = ptW c v from hp).trans (show p' = ptW c v from hp').symm
  have hemp : Precise (isemW (𝔸 := 𝔸)) .emp :=
    fun z p p' hp hp' _ _ => (show p = emp from hp).trans (show p' = emp from hp').symm
  have hbot : Precise (isemW (𝔸 := 𝔸)) .bot := fun z p p' hp _ _ _ => hp.elim
  cases Q with
  | lock c =>
    by_cases h0 : u = Val.num 0
    · rw [h0, Counting.iapp_zero]
      exact hbit c
    · by_cases h1 : u = Val.num 1
      · rw [h1, Counting.iapp_one]
        exact hemp
      · rw [Counting.iapp_other c h0 h1]
        exact hbot
  | counter =>
    cases u with
    | num n => exact hemp
    | name a => exact hbot
  | count c =>
    by_cases h0 : u = Val.num 0
    · rw [h0, iapp_count_zero]
      exact hemp
    · by_cases h1 : u = Val.num 1
      · rw [h1, iapp_count_one]
        exact hpts c _
      · rw [iapp_count_other c h0 h1]
        exact hbot
  | msg x =>
    by_cases h1 : u = Val.num 1
    · rw [h1, iapp_msg_one]
      exact hpts x _
    · rw [iapp_msg_other x h1]
      exact hemp

theorem proof_eraseP_eq_ptW {r : APart 𝔸 (Counting.IFam 𝔸) (Counting.IFml 𝔸)} {c : 𝔸} {v : Val 𝔸} :
    (erasure 𝔸 (Counting.IFam 𝔸)).eraseP r = ptW c v ↔
      ∃ h : Hist 𝔸, h.lastVal = v ∧ r = hpt (Counting.IFam 𝔸) (Counting.IFml 𝔸) c h := by
  constructor
  · intro e
    have e1 : eraseC r.1 = (Heap.single c v, (emp : FMap 𝔸 (ACell (Counting.IFam 𝔸)))) :=
      congrArg Prod.fst e
    have e2 : r.2 = emp := congrArg Prod.snd e
    obtain ⟨h, hm, hv⟩ :=
      erase_eq_single.1 (congrArg (fun w : StW 𝔸 (Counting.IFam 𝔸) => w.1) e1)
    have h2 : r.1.2 = FMap.empty := congrArg (fun w : StW 𝔸 (Counting.IFam 𝔸) => w.2) e1
    exact ⟨h, hv, Prod.ext (Prod.ext hm h2) e2⟩
  · rintro ⟨h, hv, rfl⟩
    exact Prod.ext (Prod.ext (erase_eq_single.2 ⟨h, rfl, hv⟩) rfl) rfl

theorem proof_semUp_pts (c : 𝔸) (v : Val 𝔸) (V : RA.View 𝔸) (r : APart 𝔸 (Counting.IFam 𝔸) (Counting.IFml 𝔸)) :
    ((erasure 𝔸 (Counting.IFam 𝔸)).eraseP r = ptW c v ∧ CurC V r.1) ↔
      r ∈ ptsTo (Counting.IFam 𝔸) (Counting.IFml 𝔸) c v V := by
  constructor
  · rintro ⟨e, hc⟩
    obtain ⟨h, hv, rfl⟩ := proof_eraseP_eq_ptW.1 e
    exact ⟨h, hv, (curC_hpt_iff.1 hc).1, (curC_hpt_iff.1 hc).2, rfl⟩
  · rintro ⟨h, hv, h1, h2, rfl⟩
    exact ⟨proof_eraseP_eq_ptW.2 ⟨h, hv, rfl⟩, curC_hpt_iff.2 ⟨h1, h2⟩⟩

theorem proof_semUp_isemW : (erasure 𝔸 (Counting.IFam 𝔸)).semUp (isemW (𝔸 := 𝔸)) = Counting.isem := by
  funext φ V
  induction φ with
  | bit c =>
    ext r
    constructor
    · rintro ⟨⟨b, hb, e⟩, hc⟩
      exact ⟨b, hb, (proof_semUp_pts c b V r).1 ⟨e, hc⟩⟩
    · rintro ⟨b, hb, hr⟩
      exact ⟨⟨b, hb, ((proof_semUp_pts c b V r).2 hr).1⟩, ((proof_semUp_pts c b V r).2 hr).2⟩
  | pts c v =>
    ext r
    exact proof_semUp_pts c v V r
  | emp =>
    ext r
    constructor
    · rintro ⟨e, -⟩
      exact (erasure 𝔸 (Counting.IFam 𝔸)).eq_emp_of_eraseP e
    · intro e
      obtain rfl : r = emp := e
      exact ⟨(erasure 𝔸 (Counting.IFam 𝔸)).eraseP_emp, curC_emp V⟩
  | bot =>
    ext r
    exact ⟨fun h => h.1.elim, fun h => h.elim⟩
  | tok q k Q =>
    ext r
    constructor
    · rintro ⟨⟨c, hq, hQ, e⟩, hc⟩
      obtain rfl : r = acell (Counting.IFml 𝔸) k c := eq_acell_of_eraseP (T := iThr 𝔸) e
      exact ⟨c, hq, hQ, t0_le_of_curC (T := iThr 𝔸) hc, rfl⟩
    · rintro ⟨c, hq, hQ, ht, rfl⟩
      exact ⟨⟨c, hq, hQ, eraseP_acell (T := iThr 𝔸) k c⟩, curC_acell (T := iThr 𝔸) ht⟩
  | star A B ihA ihB =>
    ext r
    constructor
    · rintro ⟨⟨a, b, ha, hb, hj⟩, hc⟩
      obtain ⟨r₁, r₂, hjr, e1, e2⟩ := (erasure 𝔸 (Counting.IFam 𝔸)).eraseP_split hj
      obtain ⟨c1, c2⟩ := ((erasure 𝔸 (Counting.IFam 𝔸)).cur_join hjr.1).1 hc
      refine ⟨r₁, r₂, hjr, ?_, ?_⟩
      · rw [← ihA]
        exact ⟨e1 ▸ ha, c1⟩
      · rw [← ihB]
        exact ⟨e2 ▸ hb, c2⟩
    · rintro ⟨r₁, r₂, hjr, h1, h2⟩
      rw [← ihA] at h1
      rw [← ihB] at h2
      exact ⟨⟨_, _, h1.1, h2.1, (erasure 𝔸 (Counting.IFam 𝔸)).eraseP_join hjr⟩,
        ((erasure 𝔸 (Counting.IFam 𝔸)).cur_join hjr.1).2 ⟨h1.2, h2.2⟩⟩

end Atomic

end RAV

end SSA.Designated
