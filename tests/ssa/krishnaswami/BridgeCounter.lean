module

import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.InstCounter.Thms

/-! Silmaril clients of Neel Krishnaswami's CAS counter at `e62cbca4`. -/

namespace SSA.RAV.Atomic.Counting

open SepAlg
open scoped ProdAlg

-- At value 1, a one-entry history witnesses the resource. It cannot be the empty part.
example (c : ℕ) :
    ∃ p, p ∈ isem (iapp (.count c) (.num 1)) (RA.View.pt c 1) ∧ p.1.1.dom = {c} := by
  rw [iapp_count_one]
  let V := RA.View.pt c 1
  let h := Hist.one 1 (by decide) (Val.num 0, V)
  let p := hpt (IFam ℕ) (IFml ℕ) c h
  have hp : p ∈ ptsTo (IFam ℕ) (IFml ℕ) c (.num 0) V :=
    ⟨h, by simp [h], by simp [h], by simp [h, V], rfl⟩
  exact ⟨p, hp, rfl⟩

-- Two copies of that resource cannot satisfy the two-increment premise.
example (c : ℕ) (V : RA.View ℕ) :
    vstar (ptsTo (IFam ℕ) (IFml ℕ) c (.num 0)) (ptsTo (IFam ℕ) (IFml ℕ) c (.num 0)) V = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨_, _, hj, ha, hb⟩
  exact ptsTo_excl ha hb hj

example (m : Mem ℕ) (V : RA.View ℕ) :
    ¬ RPoolFaults (mach ℕ) (St.init (Tree.forget (countUse (IFml ℕ))), Views.init V) m :=
  countUse_not_faults m V

-- No exit can hand the caller a name instead of a number.
example {m m' : Mem ℕ} {V V' : RA.View ℕ} {N : Finset ℕ} (a : ℕ) :
    ¬ RPoolExitsV (mach ℕ) (St.init (Tree.forget (countUse (IFml ℕ))), Views.init V)
      m N (.name a) V' m' := by
  intro hx
  obtain ⟨_, e⟩ := countUse_exits_nat hx
  cases e

end SSA.RAV.Atomic.Counting
