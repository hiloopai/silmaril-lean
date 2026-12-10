module

public import Silmaril.Machine.ArchFragment.X86.X87State.Thms

/-! # Two-bit tag updates and rotation of surviving logical slots -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Stack

open Silmaril.Machine.ArchFragment.X87State
open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.X86.Features (X87)
open Silmaril.X86.Features.Fpu Silmaril.X86.Features.Fpu.X87Ops

private theorem tag_same (x : X87) (p : Fin 8) (t : BitVec 2) :
    physTag (setPhysTag x p t) p = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 2 * p.val + i < 16 := by omega
  have hm : (3#16)[i] = true := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide +revert +kernel
  simp [physTag, setPhysTag, hi, h, hm]

private theorem tag_live (v : BitVec 80) : tagOf v ≠ 3 := by
  unfold tagOf
  split <;> first | decide | (split <;> decide)

private theorem raw_written (x : X87) (i : Fin 8) (v : BitVec 80) :
    (writeSt x i v).st i = v ∧ empty (writeSt x i v) i = false := by
  have hp : (writeSt x i v).phys i = x.phys i := rfl
  constructor
  · rw [X87.st, hp]
    simp [writeSt, setPhysTag]
  · rw [empty, hp, writeSt, tag_same]
    simpa using tag_live v

theorem written (s : State) (i : Fin 8) (v : X87Extended80) :
    (s.writeSt i v).st i = v ∧ (s.writeSt i v).empty i = false := by
  obtain ⟨hv, he⟩ := raw_written (rebuild s) i v.toBits
  simp [State.writeSt, hv, he]

theorem push_written (s : State) (v : X87Extended80) :
    (s.push v).st 0 = v ∧ (s.push v).empty 0 = false := by
  obtain ⟨hv, he⟩ := raw_written ((rebuild s).setTop ((rebuild s).top - 1)) 0 v.toBits
  simp only [State.push, push, project_st, project_empty, hv, he, X87Extended80.ofBits_toBits, and_self]

theorem pop_empty (s : State) : s.pop.empty 7 = true := by
  let x := rebuild s
  have hp : (pop x).phys 7 = x.phys 0 := by
    apply Fin.ext
    simp only [X87.phys, pop, X87.top_setTop, BitVec.toNat_add, show (1 : BitVec 3).toNat = 1 from rfl]
    omega
  rw [State.pop, project_empty]
  change empty (pop x) 7 = true
  rw [empty, hp]
  change (physTag (setPhysTag x (x.phys 0) 3) (x.phys 0) == 3) = true
  rw [tag_same]
  rfl

private theorem tag_other (x : X87) (p q : Fin 8) (t : BitVec 2) (hne : q ≠ p) :
    physTag (setPhysTag x p t) q = physTag x q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 2 * q.val + i < 16 := by omega
  by_cases hlt : 2 * q.val + i < 2 * p.val
  · simp [physTag, setPhysTag, hi, h, hlt]
  · have hw : 2 ≤ 2 * q.val + i - 2 * p.val := by omega
    simp [physTag, setPhysTag, hi, h, hlt, hw]
    intro _
    rw [show 3#16 = (3#2).setWidth 16 by decide]
    rw [BitVec.getElem_setWidth_eq_decide_getElem]
    simp [Nat.not_lt.mpr hw]

private theorem phys_ne (x : X87) {i j : Fin 8} (h : j ≠ i) : x.phys j ≠ x.phys i := by
  intro eq
  have hv := congrArg Fin.val eq
  simp only [X87.phys] at hv
  omega

private theorem raw_other (x : X87) (i j : Fin 8) (v : BitVec 80) (h : j ≠ i) :
    (writeSt x i v).st j = x.st j ∧ empty (writeSt x i v) j = empty x j := by
  have hn := phys_ne x h
  have hp : (writeSt x i v).phys j = x.phys j := rfl
  constructor
  · rw [X87.st, hp]
    simp [writeSt, setPhysTag, hn, X87.st]
  · rw [empty, hp, writeSt, tag_other _ _ _ _ hn]
    rfl

theorem write_other (s : State) (i j : Fin 8) (v : X87Extended80) (h : j ≠ i) :
    (s.writeSt i v).st j = s.st j ∧ (s.writeSt i v).empty j = s.empty j := by
  obtain ⟨hv, he⟩ := raw_other (rebuild s) i j v.toBits h
  rw [State.writeSt, project_st, project_empty, hv, he]
  exact ⟨X87Extended80.ofBits_toBits _, rfl⟩

-- Index the seven surviving positions without a wraparound precondition.
theorem push_shift (s : State) (v : X87Extended80) (i : Fin 7) :
    (s.push v).st i.succ = s.st i.castSucc ∧ (s.push v).empty i.succ = s.empty i.castSucc := by
  let x := rebuild s
  let y := x.setTop (x.top - 1)
  have hp : y.phys i.succ = x.phys i.castSucc := by
    apply Fin.ext
    simp only [y, X87.phys, X87.top_setTop, BitVec.toNat_sub, show (1 : BitVec 3).toNat = 1 from rfl,
      Fin.val_succ, Fin.val_castSucc]
    omega
  obtain ⟨hv, he⟩ := raw_other y 0 i.succ v.toBits (by simp)
  rw [State.push, push, project_st, project_empty]
  change X87Extended80.ofBits ((writeSt y 0 v.toBits).st i.succ) = _ ∧
    empty (writeSt y 0 v.toBits) i.succ = _
  rw [hv, he, X87.st, empty, hp]
  exact ⟨X87Extended80.ofBits_toBits _, rfl⟩

theorem pop_shift (s : State) (i : Fin 7) :
    s.pop.st i.castSucc = s.st i.succ ∧ s.pop.empty i.castSucc = s.empty i.succ := by
  let x := rebuild s
  have hp : (pop x).phys i.castSucc = x.phys i.succ := by
    apply Fin.ext
    simp only [X87.phys, pop, X87.top_setTop, BitVec.toNat_add, show (1 : BitVec 3).toNat = 1 from rfl,
      Fin.val_succ, Fin.val_castSucc]
    omega
  have hn : x.phys i.succ ≠ x.phys 0 := phys_ne x (by simp)
  rw [State.pop, project_st, project_empty, X87.st, empty]
  change X87Extended80.ofBits ((pop x).regs ((pop x).phys i.castSucc)) = _ ∧
    (physTag (pop x) ((pop x).phys i.castSucc) == 3) = _
  rw [hp]
  refine ⟨X87Extended80.ofBits_toBits _, ?_⟩
  change (physTag (setPhysTag x (x.phys 0) 3) (x.phys i.succ) == 3) = _
  rw [tag_other _ _ _ _ hn]
  rfl

private theorem tag_update (x : X87) (p q : Fin 8) (t : BitVec 2) :
    physTag (setPhysTag x p t) q = if q = p then t else physTag x q := by
  split
  · subst q
    exact tag_same x p t
  · exact tag_other x p q t ‹q ≠ p›

theorem write_tag (s : State) (i q : Fin 8) (v : X87Extended80) :
    physTag (rebuild (s.writeSt i v)) q =
      if q = s.phys i then tagOf v.toBits else physTag (rebuild s) q := by
  rw [rebuild_writeSt, writeSt, tag_update]
  rfl

theorem push_tag (s : State) (q : Fin 8) (v : X87Extended80) :
    physTag (rebuild (s.push v)) q =
      if q = s.phys 7 then tagOf v.toBits else physTag (rebuild s) q := by
  let x := rebuild s
  have hp : (x.setTop (x.top - 1)).phys 0 = x.phys 7 := by
    apply Fin.ext
    simp only [X87.phys, X87.top_setTop, BitVec.toNat_sub, show (1 : BitVec 3).toNat = 1 from rfl]
    omega
  rw [rebuild_push, push, writeSt, tag_update, hp]
  rfl

theorem pop_tag (s : State) (q : Fin 8) :
    physTag (rebuild s.pop) q = if q = s.phys 0 then 3 else physTag (rebuild s) q := by
  rw [rebuild_pop]
  exact tag_update (rebuild s) (s.phys 0) q 3

end Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Stack
