module

import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackAux.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackPub.Thms
import Silmaril.SSA.StandardLazyBack.Quiet.Defs

/- Independent tests of Neel Krishnaswami's free-copy observation.
These are constructed states. No entry or reachability is assumed. -/
namespace SSA.Ve2a996fe.SC.Pool.Cases

open _root_.SSA.Pool SepAlg SSA.StandardLazyBack.Quiet
open scoped ProdAlg

noncomputable section
attribute [local instance] resourceAlg

abbrev φ : Std.Fml ℕ := ⟨.emp, 0⟩
abbrev c := LCell.full false φ
abbrev sample (status : LockE Resource) (p : Finset ℕ) : RestState :=
  { rest with pool := rest.pool.withTbl (Tbl.nil.lkIns 1 (φ, status))
              prod := cell _ 1 c, priv := p }

theorem entry (s : LockE Resource) (p : Finset ℕ) :
    (sample s p).pool.lk.val 1 = some (φ,s) := FMap.val_insert_self _ _ _

theorem stored (s : LockE Resource) (p : Finset ℕ) :
    (sample s p).prod.2.2.1.val 1 = some c := FMap.val_single_self _ _

theorem freeCopy : (LzSt.shown (sample (.free emp) ∅)).2.2.1.val 1 = some (c.setHeld true) := by
  rw [LzSt.shown_cell _ (entry _ _) rfl (Finset.notMem_empty _), stored]
  rfl

theorem privateKey : (LzSt.shown (sample (.free emp) {1})).2.2.1.val 1 = none := by
  rw [LzSt.shown_cell_val, ite_eq_left (Finset.mem_singleton_self _)]

theorem heldCopy : (LzSt.shown (sample .held ∅)).2.2.1.val 1 = some c := by
  rw [LzSt.shown_cell_nf _ ?_ (Finset.notMem_empty _), stored]
  intro e he
  have eq := Option.some.inj ((entry .held ∅).symm.trans he)
  rw [← eq]
  rfl

/-- A missing table entry leaves an existing product cell alone. -/
theorem absent (x : RestState) (n : ℕ) (hx : x.pool.lk.val n = none) (hp : n ∉ x.priv) :
    (LzSt.shown x).2.2.1.val n = x.prod.2.2.1.val n :=
  LzSt.shown_cell_nf x (by simp [hx]) hp

/-- Generalized field notation on the shared state still selects the historical observer. -/
theorem different : LzSt.shown (sample .held ∅) ≠ (sample .held ∅).shown := by
  intro eq
  have bad := congrArg (fun v : Resource => v.2.2.1.val 1) eq
  rw [heldCopy, V35c1ddb8.SC.Pool.LzSt.shown_cell _ (FMap.mem_dom_of_eq_some (entry .held ∅))
    (Finset.notMem_empty _), stored] at bad
  have bit := congrArg LCell.held (Option.some.inj bad)
  cases bit

end
end SSA.Ve2a996fe.SC.Pool.Cases
