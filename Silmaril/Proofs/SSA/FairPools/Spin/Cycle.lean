module

public import Silmaril.SSA.FairPools.Spin.Defs
public import Silmaril.Proofs.SSA.FairPools.Spin.Finite

/-! A two-thread lock cycle with an unbounded history of RA publications. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ a : A} {r : ℕ}

abbrev again (ℓ : A) := Tree.node (acq ℓ) fun _ => contender ℓ

private theorem roll (ℓ : A) : contender ℓ = Tree.node (rel ℓ) fun _ => again ℓ := by
  unfold contender
  rw [Tree.dagger_fix]
  simp only [Tree.bind_node, Tree.ret_bind, Sum.elim_inr, again, contender, rel, acq]

theorem support_loop (ℓ : A) : HasSupp (contender ℓ) := by
  refine ⟨supp (rel ℓ) ∪ supp (acq ℓ), fun π hπ => ?_⟩
  have hr := supp_supports (rel ℓ) π (fun x hx => hπ x (Finset.mem_union_left _ hx))
  have ha := supp_supports (acq ℓ) π (fun x hx => hπ x (Finset.mem_union_right _ hx))
  unfold contender
  apply Tree.smul_dagger
  intro x
  change π • Tree.node (rel ℓ) (fun _ => Tree.node (acq ℓ) fun _ =>
    Tree.ret (Sum.inr PUnit.unit : PUnit ⊕ PUnit)) = _
  simp only [Tree.smul_node, Tree.smul_ret]
  rw [hr, ha]
  rfl

private theorem support_again (ℓ : A) : HasSupp (again ℓ) := by
  obtain ⟨s,h⟩ := support_loop ℓ
  refine ⟨supp (acq ℓ) ∪ s, fun π hπ => ?_⟩
  have ha := supp_supports (acq ℓ) π (fun x hx => hπ x (Finset.mem_union_left _ hx))
  have ht := h π (fun x hx => hπ x (Finset.mem_union_right _ hx))
  simp only [again, Tree.smul_node, ht]
  rw [ha]

/-- The owner has the lock at timestamp r. The next release is r+1.
Both words permit a miss at r. -/
structure Position (ℓ a : A) (r : ℕ) (free : Bool) (c : State A PUnit) : Prop where
  owner : c.pool.tree Thr.main = some (if free then again ℓ else contender ℓ)
  child : c.pool.tree (Sum.inl a) = some (Tree.op (acq ℓ))
  children : c.thr.dom = {a}
  lock : ∃ w, c.words.val ℓ = some w ∧ w.past.tick = (if free then r+1 else r) ∧
    w.state = (if free then .free else .held)
  miss : Miss c (Sum.inl a) ℓ r

theorem initial (root ℓ a : A) : Position ℓ a 1 false (contest root ℓ a) := by
  have ht : (contest root ℓ a).pool.tree (Sum.inl a) = some (Tree.op (acq ℓ)) :=
    St.tree_addThr_self (St.init (contender ℓ)) a ⟨_, Tree.supports_op (supp_supports (acq ℓ))⟩
  have hw : (contest root ℓ a).words.val ℓ = some (Word.fresh.hit .zero .zero) := FMap.val_single_self _ _
  exact ⟨St.tree_init_main (support_loop ℓ), ht, rfl, ⟨_,hw,rfl,rfl⟩,
    Tree.ret, _, _, ht, hw, RA.Hist.add_msg_self _ _ _⟩

variable {c : State A PUnit}

theorem open_word (h : Position ℓ a r false c) :
    ∃ d, Takes root c Thr.main ∅ d ∧ Position ℓ a r true d := by
  obtain ⟨w,hw,he,hs⟩ := h.lock
  change w.past.tick = r at he
  have ht : c.pool.tree Thr.main = some (Tree.node (rel ℓ) fun _ => again ℓ) := by
    rw [← roll]
    exact h.owner
  let P := c.mem.view (.inr ℓ)
  let d := snap (c.pool.setTree Thr.main (again ℓ)) (c.words.insert ℓ (w.post P 0))
    (c.mem.publish (Pool.tid root Thr.main) (.inr ℓ)) (c.known ∪ ∅)
  have ha : Takes root c Thr.main ∅ d :=
    ⟨_,_,_,_,.release (k := 0) ht hw (put_iff.mpr ⟨hs,0,rfl,rfl⟩), Finset.disjoint_empty_left _, rfl⟩
  have hb : d.words.val ℓ = some (w.post P 0) := FMap.val_insert_self _ _ _
  have hm : (w.post P 0).past.tick = r+1 := by simp [Word.post, Past.tick, he]
  refine ⟨d,ha,St.tree_setTree_self (St.main_mem_threads c.pool) (support_again ℓ), h.child,
    h.children, ⟨_,hb,hm,rfl⟩, Tree.ret, _, lift (w.winner.getD P) r, h.child, hb, ?_⟩
  simp only [Word.hist, Word.post, Past.tick, Past.log, Nat.add_zero, he]
  rw [RA.Hist.add_msg_ne _ _ (by omega), RA.Hist.add_msg_self]

theorem close_word (h : Position ℓ a r true c) :
    ∃ d, Takes root c Thr.main ∅ d ∧ Position ℓ a (r+2) false d := by
  obtain ⟨w,hw,he,hs⟩ := h.lock
  change w.past.tick = r+1 at he
  have ht : c.pool.tree Thr.main = some (Tree.node (acq ℓ) fun _ => contender ℓ) := h.owner
  let P := c.mem.view (.inr ℓ)
  let U := c.mem.view (.inl (Pool.tid root Thr.main)) ⊔ P
  let d := snap (c.pool.setTree Thr.main (contender ℓ)) (c.words.insert ℓ (w.hit P U))
    (c.mem.install (.inl (Pool.tid root Thr.main)) U) (c.known ∪ ∅)
  have ha : Takes root c Thr.main ∅ d :=
    ⟨_,_,_,_,.acquire ht hw (probe_true_iff.mpr ⟨hs,rfl,rfl⟩), Finset.disjoint_empty_left _, rfl⟩
  have hb : d.words.val ℓ = some (w.hit P U) := FMap.val_insert_self _ _ _
  have hm : (w.hit P U).past.tick = r+2 := by simp [Word.hit, Past.tick, he]
  refine ⟨d,ha,St.tree_setTree_self (St.main_mem_threads c.pool) (support_loop ℓ), h.child,
    h.children, ⟨_,hb,hm,rfl⟩, Tree.ret, _, lift U (r+2), h.child, hb, ?_⟩
  rw [Word.hist, hm, RA.Hist.add_msg_self]
  rfl

end
end SSA.FairPools.Spin.Proofs
