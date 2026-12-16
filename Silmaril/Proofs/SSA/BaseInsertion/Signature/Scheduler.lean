module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Expansion

/-! # The two labels for allocation have the same interleavings -/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref ImplementationMaps

variable {N : Type} [DecidableEq N] [Infinite N] {X Y : Type}

private theorem node_op {S : ActSig} (a : S.Act) (k : S.R a → Tree S.R X) :
    Tree.bind (Tree.op a) k = Tree.node a k := by
  simp only [Tree.op, Tree.bind_node, Tree.ret_bind]

private theorem node (a : (model N).sig.Act) (k : (model N).sig.R a → (model N).T X) :
    ∃ (b : (Std.model N).sig.Act) (g : (Std.model N).sig.R b → (model N).sig.R a),
      expand implement (Tree.node a k) = Tree.node b (fun y => expand implement (k (g y))) ∧
      ∀ (Z : Type) (h : (model N).sig.R a → (model N).T Z),
        expand implement (Tree.node a h) = Tree.node b (fun y => expand implement (h (g y))) := by
  rcases a with ⟨f | b, x⟩
  · refine ⟨⟨.inl f.impl, x⟩, id, ?_, fun _ _ => ?_⟩ <;> rw [expand_node] <;> exact node_op _ _
  · refine ⟨⟨.inr b, x⟩, id, ?_, fun _ _ => ?_⟩ <;> rw [expand_node] <;> exact node_op _ _

private theorem not_ret {r : (model N).T X} (hr : ∀ x, r ≠ Tree.ret x) :
    ∀ x, expand implement r ≠ Tree.ret x := by
  rcases r.cases with rfl | ⟨x, rfl⟩ | ⟨a, k, rfl⟩
  · rw [expand_bot]; exact Tree.bot_ne_ret
  · exact (hr _ rfl).elim
  · obtain ⟨b, g, h, _⟩ := node a k
    rw [h]
    exact fun x => (Tree.ret_ne_node x _ _).symm

private inductive Paired : (Std.model N).T (X × Y) → (Std.model N).T (X × Y) → Prop
  | both (r : (model N).T X) (s : (model N).T Y) :
      Paired (expand implement ((model N).sch.inter r s))
        ((Std.model N).sch.inter (expand implement r) (expand implement s))
  | left (r : (model N).T X) (s : (model N).T Y) :
      Paired (expand implement ((model N).sch.interL r s))
        ((Std.model N).sch.interL (expand implement r) (expand implement s))
  | right (r : (model N).T X) (s : (model N).T Y) :
      Paired (expand implement ((model N).sch.interR r s))
        ((Std.model N).sch.interR (expand implement r) (expand implement s))

theorem expand_inter (r : (model N).T X) (s : (model N).T Y) :
    expand implement ((model N).sch.inter r s) =
      (Std.model N).sch.inter (expand implement r) (expand implement s) := by
  open Machine.Sched in
  classical
  refine Tree.eq_of_bisim Paired ?_ (.both r s)
  intro u v h
  cases h with
  | both a b =>
    by_cases ha : ∃ x, a = Tree.ret x
    · obtain ⟨x, rfl⟩ := ha; left
      simp only [inter_ret_left, expand_ret, expand_bind]
    by_cases hb : ∃ y, b = Tree.ret y
    · obtain ⟨y, rfl⟩ := hb; left
      simp only [inter_ret_right, expand_ret, expand_bind]
    push Not at ha hb
    rw [inter_eq _ ha hb, inter_eq _ (not_ret ha) (not_ret hb), expand_node,
      show implement (model N).sch.ch = Tree.op (Std.model N).sch.ch from rfl]
    refine .inr (.inr (.inr ⟨(Std.model N).sch.ch, _, _, node_op (Std.model N).sch.ch _, rfl, ?_⟩))
    intro y
    change Paired (expand implement (if y = (Std.model N).sch.l then (model N).sch.interL a b
      else (model N).sch.interR a b)) _
    split <;> first | exact Paired.left _ _ | exact Paired.right _ _
  | left a b =>
    rcases a.cases with rfl | ⟨x, rfl⟩ | ⟨i, k, rfl⟩
    · left; simp only [interL, Tree.side_bot, expand_bot]
    · left; simp only [interL_ret, expand_ret, expand_bind]
    · obtain ⟨j, g, e, he⟩ := node i k
      rw [e, interL_node, interL_node, he]
      exact .inr (.inr (.inr ⟨_, _, _, rfl, rfl, fun _ => Paired.both _ _⟩))
  | right a b =>
    rcases b.cases with rfl | ⟨y, rfl⟩ | ⟨i, k, rfl⟩
    · left; simp only [interR, Tree.side_bot, expand_bot]
    · left; simp only [interR_ret, expand_ret, expand_bind]
    · obtain ⟨j, g, e, he⟩ := node i k
      rw [e, interR_node, interR_node, he]
      exact .inr (.inr (.inr ⟨_, _, _, rfl, rfl, fun _ => Paired.both _ _⟩))

end SSA.BaseInsertion.Signature.Proofs
