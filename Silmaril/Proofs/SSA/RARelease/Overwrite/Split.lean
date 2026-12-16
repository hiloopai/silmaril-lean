module

public import Silmaril.SSA.RARelease.Overwrite.Defs
import Silmaril.Proofs.SSA.RARelease.Sequence.Soundness
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

/-! Split a free rational segment into two fresh segments that dovetail. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open RADKL Sequence Sequence.Proofs
variable {n : ℕ} {V : Type} {μ : Mem n V} {a : View n} {m : Msg n V}

theorem split (hm : ValidMem μ) (ha : Down μ a) (wr : Publishes μ a m) (v : V) :
    ∃ d e : Msg n V, d.loc = m.loc ∧ d.val = v ∧ {e with start := d.start} = m ∧
      Publishes μ a d ∧ Publishes (extend μ d) d.view e ∧ Dovetail d e := by
  obtain ⟨seg, adv, upd, gap⟩ := (Sequence.publishes_iff hm ha).mp wr
  obtain ⟨t, lo, hi⟩ := exists_between (max_lt seg adv)
  let d : Msg n V := ⟨m.loc, v, m.start, Function.update a m.loc t⟩
  let e := {m with start := t}
  have tm : d.time = t := Function.update_self ..
  have ds : d.start < d.time := tm.symm ▸ (le_max_left ..).trans_lt lo
  have da : a d.loc < d.time := tm.symm ▸ (le_max_right ..).trans_lt lo
  have first : Publishes μ a d := by
    apply publish hm ha ds da (by rw [tm])
    intro f h key
    rw [tm]
    exact (gap _ h key).imp id (hi.le.trans ·)
  have ea : d.view e.loc < e.time := tm.trans_lt hi
  have eu : e.view = Function.update d.view e.loc e.time := by
    change m.view = Function.update (Function.update a m.loc t) m.loc m.time
    simpa only [Function.update_idem] using upd
  have second : Publishes (extend μ d) d.view e := by
    apply publish first.valid (first.valid.causal _ in_extend) hi ea eu
    intro f h key
    rcases mem_extend.mp h with same | old
    · subst f; exact .inl tm.le
    · exact (gap _ old key).imp (·.trans (ds.trans_eq tm).le) id
  exact ⟨d, e, rfl, rfl, rfl, first, second, rfl, tm, update_le ea eu, ds, hi⟩

end SSA.RARelease.Overwrite.Proofs
