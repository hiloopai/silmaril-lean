module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples
import Silmaril.Proofs.SSA.FairPools.Polling.Loop
import Silmaril.Proofs.SSA.FairPools.Polling.Flag

/-! Three legal data reads after publication. Reading zero leaves the
parent's entire view unchanged. Reading one commits the writer's view. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root a x : A}

abbrev one (x : A) : RA.View A := RA.View.zero.set x 1

@[expose] def post (root a x : A) (done : Bool) : State A PUnit :=
  let m := (afterWrite root a x 1).mem
  snap ((St.init (if done then Tree.ret PUnit.unit else loop x)).addThr a (background x))
    FMap.empty (if done then m.install (.inl root) (RA.View.zero ⊔ one x) else m)
    ({root, x} ∪ {a})

theorem pending : (post root a x false).pool.tree Thr.main = some (loop x) :=
  St.tree_init_main (supported x)

theorem finished : (post root a x true).pool.tree Thr.main = some (Tree.ret PUnit.unit) :=
  St.tree_init_main ⟨∅, Tree.supports_ret_iff.mpr fun _ _ => rfl⟩

theorem clock (b : Bool) : (post root a x b).mem.clock.ts x = 1 := by
  cases b <;> simp [post, snap, afterWrite, Memory.install, Memory.write, Memory.initial]

theorem live (b : Bool) : x ∈ (post root a x b).mem.heap.dom := by
  cases b <;> simp [post, snap, afterWrite, Memory.install, Memory.write, Memory.initial, Heap.set]

theorem message (b : Bool) :
    ((post root a x b).mem.log x).msg 1 = some (Val.num 1, one x) := by
  cases b <;> simp [post, snap, afterWrite, Memory.install, Memory.write, Memory.initial, one]

private theorem parent_view (h : root ≠ a) : (post root a x false).mem.view (.inl root) = .zero := by
  simp [post, snap, afterWrite, Memory.write, Memory.initial, h]

omit [Infinite A] in
private theorem same (V : RA.View A) : V ⊔ V = V :=
  RA.View.ext_ts (funext fun y => by simp)

theorem old (h : root ≠ a) :
    Sample root (post root a x false) Thr.main x 0 (post root a x false) := by
  let c := post root a x false
  have ho : (c.mem.log x).msg 0 = some (Val.num 0, RA.View.zero) := by
    simp [c, post, snap, afterWrite, Memory.write, Memory.initial, RA.Hist.add_msg_ne, Heap.single_val]
  have hv : c.mem.view (.inl (Pool.tid root Thr.main)) = .zero := parent_view h
  refine ⟨_, .num 0, .zero, pending.trans (congrArg some (unfold_loop x)),
    live false, by rw [hv]; exact le_rfl, ho, ?_⟩
  change c = snap (c.pool.setTree Thr.main (branch x (.num 0))) c.words
    (c.mem.install _ (c.mem.view _ ⊔ RA.View.zero)) c.known
  rw [← hv, same, reinstall, show branch x (.num 0) = loop x by simp [branch]]
  rfl

theorem new (h : root ≠ a) :
    Sample root (post root a x false) Thr.main x 1 (post root a x true) := by
  have hv : (post root a x false).mem.view (.inl (Pool.tid root Thr.main)) = .zero := parent_view h
  refine ⟨_, .num 1, one x, pending.trans (congrArg some (unfold_loop x)),
    live false, by rw [hv]; exact Nat.zero_le _, message false, ?_⟩
  rw [hv, show branch x (.num 1) = Tree.ret PUnit.unit by simp [branch]]
  rfl

theorem child (h : root ≠ a) (b : Bool) :
    Sample root (post root a x b) (.inl a) x 1 (post root a x b) := by
  let c := post root a x b
  have ht : c.pool.tree (.inl a) = some (background x) :=
    St.tree_addThr_self _ a (background_supported x)
  have hv : c.mem.view (.inl (Pool.tid root (.inl a))) = one x := by
    change c.mem.view (.inl a) = one x
    cases b <;> simp [c, post, snap, afterWrite, Memory.install, Memory.write, Memory.initial, one, Ne.symm h]
  refine ⟨_, .num 1, one x, ht.trans (congrArg some (unfold_background x)),
    live b, by rw [hv, RA.View.set_ts_self], message b, ?_⟩
  change c = snap (c.pool.setTree (.inl a) (background x)) c.words
    (c.mem.install _ (c.mem.view _ ⊔ one x)) c.known
  rw [← hv, same, reinstall]
  let s := St.init (if b then Tree.ret PUnit.unit else loop x)
  change c = snap ((s.addThr a (background x)).setTree (.inl a) (background x)) c.words c.mem c.known
  rw [replace_child]
  rfl

theorem start_post : post root a x false = afterWrite root a x 1 := rfl

theorem post_signal (h : root ≠ a) (b : Bool) {r : ℕ} {v : Val A} {U}
    (hr : 1 ≤ r) (hm : ((post root a x b).mem.log x).msg r = some (v,U)) : v = .num 1 := by
  have hs : (post root a x false).mem.WF := (stale_read a root x h).2.1
  have hu : ((post root a x false).mem.log x).msg r ≠ none := by
    have he : (post root a x b).mem.log = (post root a x false).mem.log := by cases b <;> rfl
    rw [← he, hm]
    exact Option.some_ne_none _
  have hl := (hs.last x).2 r hu
  rw [clock false] at hl
  have : r = 1 := by omega
  subst r
  exact (Prod.mk.inj (Option.some.inj (hm.symm.trans (message b)))).1

theorem eligible {b : Bool} {i : Thr A} (h : Eligible root (post root a x b) i) :
    i = .inl a ∨ (i = Thr.main ∧ b = false) := by
  obtain ⟨l, κ, ht⟩ := actor h
  cases i with
  | inl y =>
    have hs := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, ht⟩)
    change y ∈ ({a} : Finset A) at hs
    exact .inl (congrArg Sum.inl (Finset.mem_singleton.mp hs))
  | inr u =>
    cases u
    cases b
    · exact .inr ⟨rfl, rfl⟩
    exact (Tree.ret_ne_node _ _ _ (Option.some.inj (finished.symm.trans ht))).elim

theorem alternatives (h : root ≠ a) :
    let c := afterWrite root a x 1
    c.mem.WF ∧ c.pool.tree Thr.main = some (loop x) ∧
      Sample root c Thr.main x 0 c ∧ Sample root c (.inl a) x 1 c ∧
      ∃ d, Sample root c Thr.main x 1 d ∧ d.pool.tree Thr.main = some (Tree.ret PUnit.unit) ∧
        (d.mem.view (.inl root)).ts x = 1 := by
  refine ⟨(stale_read a root x h).2.1, pending, old h, child h false, _, new h, finished, ?_⟩
  simp [post, snap, Memory.install, one]

end
end SSA.FairPools.Polling.Proofs
