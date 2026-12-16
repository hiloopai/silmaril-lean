module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Runs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open RaceUB
open _root_.SSA (St Thr)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {c d : Source X} {B : Finset Nat} {es : List (Action Nat)}
  {i : Thr Nat} {k : Nat} {f : PUnit → SchedulerRA.Tree X}

theorem acquire_wait (here : d.pool.tree i = some (SSA.Tree.node ⟨.inr .acquire, k⟩ f))
    (held : d.pool.lk.val k = some .held) : ¬ d.pool.Enabled i := by
  rintro ⟨t, ht, live⟩
  rw [Option.some.inj (ht.symm.trans here)] at live
  exact (St.enabledT_acquire_iff.mp live) held

theorem join_wait (here : d.pool.tree i = some (SSA.Tree.node ⟨.inr .join, k⟩ f))
    (wait : d.pool.JoinWait k) : ¬ d.pool.Enabled i := by
  rintro ⟨t, ht, live⟩
  rw [Option.some.inj (ht.symm.trans here)] at live
  exact (St.enabledT_join_iff.mp live) wait

theorem alone_held (here : d.pool.tree Thr.main = some (SSA.Tree.node ⟨.inr .acquire, k⟩ f))
    (held : d.pool.lk.val k = some .held) (alone : d.pool.thr.dom = ∅) :
    (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap := by
  left
  constructor
  · rintro ⟨v, ret, _⟩
    exact SSA.Tree.ret_ne_node v _ _ (ret.symm.trans (Option.some.inj here))
  · intro t
    cases t with
    | inr u => exact acquire_wait here held
    | inl j =>
      rintro ⟨child, ht, _⟩
      have mem := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨child, ht⟩)
      simp [alone] at mem

theorem missing_join (path : Path root c es B d)
    (here : d.pool.tree i = some (SSA.Tree.node ⟨.inr .join, k⟩ f)) (bad : ¬ d.pool.Joinable k) :
    SSA.RAModelBridge.out root c = none ∧
      (SSA.Std.model Nat).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap := by
  exact fault path (.join here bad)

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
