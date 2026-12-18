module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Defs

/-! Independent batching proof for Neel Krishnaswami's tree iteration. -/

public section

universe u

namespace SSA.Tree.StageLink.Proofs

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}
  (c : X → Tree R (Y ⊕ X))

private theorem cut_zero (d : X → Tree R Y) : cutOff c d 0 = d :=
  funext fun x => ret_bind (Sum.inr x) (Sum.elim ret d)

private theorem cut_succ (d : X → Tree R Y) (n : ℕ) :
    cutOff c d (n + 1) = dagF c (cutOff c d n) :=
  funext (cutOff_succ c d n)

private theorem cut_comm (d : X → Tree R Y) (n : ℕ) :
    cutOff c (dagF c d) n = dagF c (cutOff c d n) := by
  induction n with
  | zero => rw [cut_zero, cut_zero]
  | succ n ih => rw [cut_succ, ih, cut_succ]

/-- One unfolding commutes with a batch, so it takes the least batch fixed
point to a batch fixed point. Once the first unfolding increases the tree,
monotonicity and a positive batch force it to be stationary. -/
theorem dagger_batch {n : ℕ} (hn : 0 < n) : dagger (rounds c n) = dagger c := by
  let b := dagger (rounds c n)
  have fixBatch : cutOff c b n = b := funext fun x => (dagger_fix (rounds c n) x).symm
  have fixNext : cutOff c (dagF c b) n = dagF c b := by rw [cut_comm, fixBatch]
  have up : b ≤ dagF c b := dagger_le (rounds c n) fun x => (congrFun fixNext x).le
  have grow : ∀ k, b ≤ cutOff c b k := by
    intro k
    induction k with
    | zero => rw [cut_zero]
    | succ k ih =>
      rw [cut_succ]
      exact up.trans ((dagF_cont c).monotone ih)
  have down : dagF c b ≤ b := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [cut_succ] at fixBatch
    exact ((dagF_cont c).monotone (grow k)).trans_eq fixBatch
  exact le_antisymm
    (dagger_le (rounds c n) fun x => (dagger_rounds c n x).ge)
    (dagger_le c down)

theorem dagger_zero (x : X) : dagger (rounds c 0) x = ⊥ := by
  apply bot_unique
  exact dagger_le (rounds c 0) (φ := fun _ => ⊥)
    (fun y => (congrFun (cut_zero c (fun _ => ⊥)) y).le) x

theorem go_zero_iff : go (rounds c 0) = go c ↔ ∀ x, dagger c x = ⊥ := by
  constructor
  · intro h x
    exact (congrFun h (.inr x)).symm.trans (dagger_zero c x)
  · intro h
    funext z
    cases z with
    | inl y => rfl
    | inr x => exact (dagger_zero c x).trans (h x).symm

end SSA.Tree.StageLink.Proofs
