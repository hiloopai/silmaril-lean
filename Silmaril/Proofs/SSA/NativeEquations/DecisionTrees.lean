module

public import Silmaril.SSA.NativeEquations.Decisions.Model

/-! # The distinguished action separates a recursive leaf from an internal test -/

public section

namespace SSA.NativeEquations.Decisions.Proofs

variable {E X Y A : Type}

theorem expand_bind (b : Body E) (p q : Tree (Reply E) X) (k : X → Tree (Reply E) Y) :
    Tree.bind (expand p q b) k = expand (Tree.bind p k) (Tree.bind q k) b := by
  induction b with
  | leaf bit => cases bit <;> rfl
  | node e l r il ir =>
    simp only [expand, Tree.bind_node]
    congr 1
    funext z
    cases z
    · exact il
    · exact ir

theorem marked_bind (b : Body E) (p q : Tree (Reply E) X) (k : X → Tree (Reply E) Y) :
    Tree.bind (marked b p q) k = marked b (Tree.bind p k) (Tree.bind q k) := by
  simp only [marked, Tree.bind_node, expand_bind]

theorem run_unfold (b : Body E) (x : X) (a : A) :
    run b x a = marked b (Tree.ret x) (run b x a) := by
  unfold run
  conv_lhs => erw [ContMonad.iter_apply]
  change Tree.bind (marked b _ _) _ = _
  erw [marked_bind, Tree.ret_bind, Tree.ret_bind]
  rfl

/-- The marked root of the recursive continuation makes the two leaf classes
and each internal test distinguishable by their first observations. -/
private theorem expand_inj (x : X) (k : Unit ⊕ Unit → Tree (Reply E) X) :
    Function.Injective (expand (Tree.ret x) (Tree.node none k)) := by
  intro b c h
  induction b generalizing c with
  | leaf bit =>
    cases c with
    | leaf bit' =>
      cases bit <;> cases bit'
      · rfl
      · exact (Tree.ret_ne_node x _ _ h).elim
      · exact (Tree.ret_ne_node x _ _ h.symm).elim
      · rfl
    | node e l r =>
      cases bit
      · exact (Tree.ret_ne_node x _ _ h).elim
      · cases Tree.node_act_inj h
  | node e l r il ir =>
    cases c with
    | leaf bit =>
      cases bit
      · exact (Tree.ret_ne_node x _ _ h.symm).elim
      · cases Tree.node_act_inj h
    | node f l' r' =>
      have : e = f := Option.some.inj (Tree.node_act_inj h)
      subst f
      have hc := Tree.node_inj h
      exact congrArg₂ (Silmaril.ATree.node e) (il (congrFun hc (.inl ()))) (ir (congrFun hc (.inr ())))

theorem run_inj (x : X) (a : A) {b c : Body E} (h : run b x a = run c x a) : b = c := by
  have both := (run_unfold b x a).symm.trans (h.trans (run_unfold c x a))
  rw [h, run_unfold c x a] at both
  exact expand_inj x _ (congrFun (Tree.node_inj both) (.inl ()))

private noncomputable def round (b : Body E) (x : X) (a : A) : Unit × A → (M E).T (X ⊕ A) :=
  fun _ => marked b (Tree.ret (.inl x)) (Tree.ret (.inr a))

private theorem run_state (b : Body E) (x : X) (a : A) {B : Type} (a' : B) :
    run b x a = run b x a' := by
  apply congrFun ((M E).iter_unif (fun _ => a') (round b x a) (round b x a') ?_) ((), a)
  funext p
  change Tree.bind (marked b _ _) _ = _
  erw [marked_bind, Tree.ret_bind, Tree.ret_bind]
  rfl

theorem run_map (b : Body E) (x : X) (a : A) (f : X → Y) {B : Type} (a' : B) :
    Tree.bind (run b x a) (fun v => Tree.ret (f v)) = run b (f x) a' := by
  rw [← run_state b (f x) a a']
  have h := congrFun ((M E).iter_bind (round b x a) (fun p => (M E).ret (f p.2))) ((), a)
  refine h.trans ?_
  unfold run
  congr 1
  funext p
  change Tree.bind (marked b _ _) _ = _
  erw [marked_bind, Tree.ret_bind, Tree.ret_bind]
  change marked b (Tree.bind (Tree.ret (f x)) _) _ = _
  erw [Tree.ret_bind]
  rfl

end SSA.NativeEquations.Decisions.Proofs
